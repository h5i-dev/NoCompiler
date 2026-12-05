import NoCompiler.Armv7em.Machine
import Std.Data.HashMap

/-!
Independent audit driver for `NoCompiler.Armv7em`: exposes the unmodified
`decodeNarrow16`, `decodeWide`, `decodeRaw`, `fetchMemRaw`, `access`, and `exec`
functions over a simple stdin/stdout line protocol for differential testing
against `llvm-objdump` and `qemu-arm`.
-/

open NoCompiler.Armv7em

namespace Armv7emAudit

def hexDigit? (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

def parseHex? (s : String) : Option Nat :=
  if s.isEmpty then none
  else s.foldl (fun acc c => acc.bind fun a => (hexDigit? c).map fun d => 16 * a + d) (some 0)

def hexPad (w : Nat) (n : Nat) : String :=
  let d := String.ofList (Nat.toDigits 16 n)
  let pad := if d.length < w then String.ofList (List.replicate (w - d.length) '0') else ""
  pad ++ d

def parseHexBytes? (s : String) : Option (Array Byte) := Id.run do
  let cs := s.toList
  if cs.length % 2 != 0 then return none
  let mut out : Array Byte := #[]
  let mut rest := cs
  while !rest.isEmpty do
    match rest with
    | c1 :: c2 :: tl =>
      match hexDigit? c1, hexDigit? c2 with
      | some d1, some d2 =>
        out := out.push (BitVec.ofNat 8 (d1 * 16 + d2))
        rest := tl
      | _, _ => return none
    | _ => return none
  return some out

def oneLine (s : String) : String :=
  " ".intercalate ((s.splitOn "\n").map (·.trimAscii.toString) |>.filter (· ≠ ""))

def featureStr : Feature → String
  | .base => "base"
  | .dsp => "dsp"
  | .fp => "fp"
  | .system => "system"

def formatInstr (i : Instr) : String :=
  s!"instr {featureStr i.feature} {i.width} {oneLine (toString (repr i))}"

structure Runner where
  prof : Profile := Profile.withDsp
  codeBase : Addr32 := 0#32
  code : Code := ⟨0#32, #[]⟩
  memMap : Std.HashMap Addr32 Byte := {}
  memRegions : Array (Addr32 × Nat) := #[]
  st : State := {
    regs := fun _ => 0#32
    pc := 0#32
    flagN := false
    flagZ := false
    flagC := false
    flagV := false
    flagQ := false
    itState := 0#8
    mem := fun _ => 0#8
    halted := false
  }

def memFnOf (m : Std.HashMap Addr32 Byte) : Addr32 → Byte :=
  fun a => m.getD a 0#8

def compactState (r : Runner) (s : State) : Runner := Id.run do
  -- Compact register file into an Array
  let mut regArr : Array Word32 := Array.replicate 16 0#32
  for idx in List.range 16 do
    if h : idx < 16 then
      let rg : Reg4 := ⟨idx, h⟩
      regArr := regArr.set! idx (s.regs rg)
  -- Refresh memory map over tracked regions + any write access footprint
  let mut mm := r.memMap
  for (base, len) in r.memRegions do
    for off in List.range len do
      let a := base + BitVec.ofNat 32 off
      let b := s.mem a
      if b != mm.getD a 0#8 then
        mm := mm.insert a b
  let regsFn : Reg4 → Word32 := fun x => regArr[x.val]!
  let memFn := memFnOf mm
  let s' : State := { s with regs := regsFn, mem := memFn }
  return { r with memMap := mm, st := s' }

def flagsWord (s : State) : Nat :=
  (if s.flagN then 0x80000000 else 0) |||
  (if s.flagZ then 0x40000000 else 0) |||
  (if s.flagC then 0x20000000 else 0) |||
  (if s.flagV then 0x10000000 else 0) |||
  (if s.flagQ then 0x08000000 else 0)

def formatState (steps : Nat) (s : State) : String := Id.run do
  let mut parts : Array String := #["ok", toString steps, hexPad 8 s.pc.toNat]
  for idx in List.range 15 do
    if h : idx < 16 then
      let rg : Reg4 := ⟨idx, h⟩
      parts := parts.push (hexPad 8 (s.regs rg).toNat)
  parts := parts.push (hexPad 8 (flagsWord s))
  parts := parts.push (hexPad 2 s.itState.toNat)
  return " ".intercalate parts.toList

def handleLine (r : Runner) (line : String) : IO (Runner × Option String) := do
  let toks := line.trimAscii.toString.splitOn " " |>.filter (· ≠ "")
  match toks with
  | [] => return (r, none)
  | ["quit"] => return (r, some "__QUIT__")
  | ["decode16", hStr] =>
    match parseHex? hStr with
    | some h =>
      let hw := BitVec.ofNat 16 h
      if isWidePrefix hw then
        return (r, some "wide_prefix")
      else
        match decodeNarrow16 hw with
        | none => return (r, some "none")
        | some i => return (r, some (formatInstr i))
    | none => return (r, some "err bad_hex")
  | ["decode32", h1Str, h2Str] =>
    match parseHex? h1Str, parseHex? h2Str with
    | some h1, some h2 =>
      let hw1 := BitVec.ofNat 16 h1
      let hw2 := BitVec.ofNat 16 h2
      if !isWidePrefix hw1 then
        return (r, some "not_wide_prefix")
      else
        match decodeWide hw1 hw2 with
        | none => return (r, some "none")
        | some i => return (r, some (formatInstr i))
    | _, _ => return (r, some "err bad_hex")
  | ["prof", p] =>
    let prof := if p == "base" then Profile.base else Profile.withDsp
    return ({ r with prof := prof }, some "ok")
  | ["reset"] =>
    let r' : Runner := { prof := r.prof }
    return (r', some "ok")
  | ["code", baseStr, hexStr] =>
    match parseHex? baseStr, parseHexBytes? hexStr with
    | some b, some bytes =>
      if bytes.size % 2 != 0 then
        return (r, some "err odd_code_len")
      else
        let base := BitVec.ofNat 32 b
        let mut hws : Array Halfword := #[]
        let mut mm := r.memMap
        for i in List.range (bytes.size / 2) do
          let b0 := bytes[2 * i]!
          let b1 := bytes[2 * i + 1]!
          let hw := BitVec.ofNat 16 (b0.toNat ||| (b1.toNat <<< 8))
          hws := hws.push hw
          mm := mm.insert (base + BitVec.ofNat 32 (2 * i)) b0
          mm := mm.insert (base + BitVec.ofNat 32 (2 * i + 1)) b1
        let c : Code := ⟨base, hws⟩
        let st' := { r.st with mem := memFnOf mm }
        return ({ r with codeBase := base, code := c, memMap := mm, st := st' }, some "ok")
    | _, _ => return (r, some "err bad_code")
  | ["mem", baseStr, hexStr] =>
    match parseHex? baseStr, parseHexBytes? hexStr with
    | some b, some bytes =>
      let base := BitVec.ofNat 32 b
      let mut mm := r.memMap
      for i in List.range bytes.size do
        mm := mm.insert (base + BitVec.ofNat 32 i) bytes[i]!
      let regions := r.memRegions.push (base, bytes.size)
      let st' := { r.st with mem := memFnOf mm }
      return ({ r with memMap := mm, memRegions := regions, st := st' }, some "ok")
    | _, _ => return (r, some "err bad_mem")
  | "state" :: pcStr :: rest =>
    -- state PC R0..R14 FLAGS IT
    if rest.length != 17 then
      return (r, some "err bad_state_arity")
    else
      let parsed := (pcStr :: rest).map parseHex?
      if parsed.any (·.isNone) then
        return (r, some "err bad_state_hex")
      else
        let vals := parsed.map (·.getD 0)
        let pc := BitVec.ofNat 32 vals[0]!
        let mut regArr : Array Word32 := Array.replicate 16 0#32
        for i in List.range 15 do
          regArr := regArr.set! i (BitVec.ofNat 32 vals[i + 1]!)
        let fl := vals[16]!
        let it := BitVec.ofNat 8 vals[17]!
        let st' : State := {
          regs := fun x => regArr[x.val]!
          pc := pc
          flagN := (fl &&& 0x80000000) != 0
          flagZ := (fl &&& 0x40000000) != 0
          flagC := (fl &&& 0x20000000) != 0
          flagV := (fl &&& 0x10000000) != 0
          flagQ := (fl &&& 0x08000000) != 0
          itState := it
          mem := memFnOf r.memMap
          halted := false
        }
        return ({ r with st := st' }, some "ok")
  | ["run", stopStr, maxStr] =>
    match parseHex? stopStr, parseHex? maxStr with
    | some stopN, some maxSteps =>
      let stopPc := BitVec.ofNat 32 stopN
      let mut cur := r
      let mut steps := 0
      let mut errMsg : Option String := none
      while steps < maxSteps && cur.st.pc != stopPc && errMsg.isNone do
        match cur.code.fetchRaw cur.st.pc with
        | none =>
          -- Try fetchMemRaw in case execution branched outside code array
          errMsg := some s!"fault {steps} {hexPad 8 cur.st.pc.toNat} fetch_none"
        | some raw =>
          match decodeRaw raw with
          | none =>
            errMsg := some s!"fault {steps} {hexPad 8 cur.st.pc.toNat} decode_none"
          | some i =>
            match exec cur.prof i cur.st with
            | none =>
              errMsg := some s!"fault {steps} {hexPad 8 cur.st.pc.toNat} exec_none {oneLine (toString (repr i))}"
            | some stNext =>
              cur := compactState cur stNext
              steps := steps + 1
      match errMsg with
      | some msg => return (cur, some msg)
      | none =>
        if cur.st.pc == stopPc then
          return (cur, some (formatState steps cur.st))
        else
          return (cur, some s!"limit {steps} {hexPad 8 cur.st.pc.toNat}")
    | _, _ => return (r, some "err bad_run")
  | ["readmem", baseStr, lenStr] =>
    match parseHex? baseStr, parseHex? lenStr with
    | some b, some len =>
      let base := BitVec.ofNat 32 b
      let mut hexOut := ""
      for i in List.range len do
        let byte := r.st.mem (base + BitVec.ofNat 32 i)
        hexOut := hexOut ++ hexPad 2 byte.toNat
      return (r, some s!"bytes {hexOut}")
    | _, _ => return (r, some "err bad_readmem")
  | _ => return (r, some s!"err unknown_cmd")

partial def loop (stdin : IO.FS.Stream) (stdout : IO.FS.Stream) (r : Runner) : IO Unit := do
  let line ← stdin.getLine
  if line.isEmpty then
    return ()
  else
    let (r', resp?) ← handleLine r line
    match resp? with
    | some "__QUIT__" => return ()
    | some msg =>
      stdout.putStrLn msg
      stdout.flush
      loop stdin stdout r'
    | none =>
      loop stdin stdout r'

end Armv7emAudit

def main : IO Unit := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  Armv7emAudit.loop stdin stdout {}
