import NoCompiler.Deployment.RV64.Linux.SysE
import NoCompiler.Deployment.RV64.Liveness.DeadEntry
open NoCompiler.ISA.RV64

/-!
# The dead-map scan skipping a replaced region's entries

The one-shot theorems take the step and `ecall` facts outside the replaced regions only
(`DeadWStepHypO`, `SysHypWO`): inside an in-place region the run is the segment's. The dead map
may then hold entries inside such a region `Dq` for the candidate's run (its entry, which the
calls into it need) that the original's words there need not respect: `deadOkXO` is `deadOkX`
skipping them (and its steps checked with the operations' arities, `deadStepOkA`: an opaque
operation's result agrees when its sources do), and `deadWStepHypO_of_scan`, `sysHypWO_of_regsE` are the scan lemmas over it
(copies of `deadWStepHyp_of_scan`, `sysHypW_of_regsE` with the pc outside `Dq`).
-/
namespace NoCompiler.Deployment.RV64
open NoCompiler.Rel
open NoCompiler NoCompiler.Machine NoCompiler.Rel NoCompiler.Rel.Replacement
open NoCompiler.ISA.RV64.Mixed (Image Width Operation decodeFetched)
open NoCompiler.ISA.RV64.Rel.Replacement.Context

/-- `deadOkX` over the entries outside `Dq`. -/
def deadOkXO (fetch : Word → Option (Width × BitVec 32)) (D Dq : Dom) (K : DeadMap)
    (Xs : List Word) : Bool :=
  K.all fun p => decide (Dq.mem p.1) || (!decide (D.mem p.1) &&
    if fetch p.1 = some (.ordinary, 0x00000073) then deadSysOk K p.1
    else if Xs.contains p.1 then deadJumpOk fetch K p.1 else deadStepOkA fetch K p.1)

/-- `deadOkXO` at one entry of the map (to split the scan of a long map). -/
def deadOkXOAt (fetch : Word → Option (Width × BitVec 32)) (D Dq : Dom) (K : DeadMap)
    (Xs : List Word) (p : Word × List NoCompiler.Reg) : Bool :=
  decide (Dq.mem p.1) || (!decide (D.mem p.1) &&
    if fetch p.1 = some (.ordinary, 0x00000073) then deadSysOk K p.1
    else if Xs.contains p.1 then deadJumpOk fetch K p.1 else deadStepOkA fetch K p.1)

theorem deadOkXO_eq (fetch : Word → Option (Width × BitVec 32)) (D Dq : Dom) (K : DeadMap)
    (Xs : List Word) : deadOkXO fetch D Dq K Xs = K.all (deadOkXOAt fetch D Dq K Xs) := rfl

/-- `stackOk` at one entry of the stack map. -/
def stackOkAt (fetch : Word → Option (Width × BitVec 32)) (D : Dom) (K : DeadMap) (S : StackMap)
    (Xr Xj : List Word) (p : Word × Win) : Bool :=
  !decide (D.mem p.1) &&
    (decide (fetch p.1 = some (.ordinary, 0x00000073)) || stackStepOk fetch K S Xr Xj p.1)

theorem stackOk_eq (fetch : Word → Option (Width × BitVec 32)) (D : Dom) (K : DeadMap)
    (S : StackMap) (Xr Xj : List Word) :
    stackOk fetch D K S Xr Xj = S.all (stackOkAt fetch D K S Xr Xj) := rfl

theorem deadOkXO_mem {fetch : Word → Option (Width × BitVec 32)} {D Dq : Dom} {K : DeadMap}
    {Xs : List Word} (h : deadOkXO fetch D Dq K Xs = true) {pc : Word} {ks : List NoCompiler.Reg}
    (hk : K.lookup pc = some ks) (hn : ¬ Dq.mem pc) :
    ¬ D.mem pc ∧ (fetch pc = some (.ordinary, 0x00000073) → deadSysOk K pc = true) ∧
      (fetch pc ≠ some (.ordinary, 0x00000073) → Xs.contains pc = true → deadJumpOk fetch K pc = true) ∧
      (fetch pc ≠ some (.ordinary, 0x00000073) → Xs.contains pc = false → deadStepOkA fetch K pc = true) := by
  have := List.all_eq_true.mp h _ (lookup_mem hk)
  simp only [hn, decide_false, Bool.false_or, Bool.and_eq_true] at this
  obtain ⟨hD, hc⟩ := this
  refine ⟨by simpa using hD, fun he => ?_, fun he hx => ?_, fun he hx => ?_⟩
  · rw [if_pos he] at hc; exact hc
  · rw [if_neg he, if_pos hx] at hc; exact hc
  · rw [if_neg he, if_neg (by rw [hx]; decide)] at hc; exact hc

theorem deadRegStepO {E : SysEnv} {imgL : Image} {P : Dom} {s0 : NoCompiler.ISA.RV64.Mixed.State} {D : Dom}
    {Z1 : Word → Prop} {K : DeadMap} {Xd : List Word} {l t l' : NoCompiler.ISA.RV64.Mixed.State}
    {Dq : Dom} (hdead : deadOkXO imgL.fetch D Dq K Xd = true) (hjump : DeadJumpHyp E imgL P s0 K Xd)
    (reach : ReachedM E imgL P s0 l) (hl : inP P l) (hn : ¬ Dq.mem l.integer.pc) (hs : imgL.fetch l.integer.pc ≠ some (.ordinary, 0x00000073))
    (miss : ∀ raw op, imgL.fetch l.integer.pc = some raw → decodeFetched raw = some op →
      ∀ e ∈ NoCompiler.ISA.RV64.Lowering.Mixed.evs (raw.1, op) l, MissesRd Z1 e)
    (ag : AgV (vAt K l.integer.pc) Z1 l t) (st : NoCompiler.ISA.RV64.Mixed.Step imgL Perm.top l l') :
    ∃ t', NoCompiler.ISA.RV64.Mixed.Step imgL Perm.top t t' ∧ AgV (vAt K l'.integer.pc) Z1 l' t' := by
  cases hks : K.lookup l.integer.pc with
  | none =>
    rw [vAt_none hks] at ag
    obtain ⟨t', st', ag'⟩ := step_congrM (imgR := imgL) st rfl miss ag
    exact ⟨t', st', agV_mono (fun _ _ => rfl) ag'⟩
  | some ks =>
    have ⟨_, _, hj, hstep⟩ := deadOkXO_mem hdead hks hn
    cases hx : Xd.contains l.integer.pc with
    | false =>
      cases st with
      | @exec raw op f d live allowed run =>
        obtain ⟨a, L, hp, hL, hF, hcov⟩ := deadStepA_post (hstep hs hx) f d
        exact step_congr_postW (.exec f d live allowed run) hp (flagBit_all _ hF)
          (fun r hr => vLe_sound (hcov _ (step_succ (.exec f d live allowed run) f d hL)) r hr) miss ag
    | true =>
      have hjo := hj hs hx
      unfold deadJumpOk at hjo
      cases hp : postAt imgL.fetch K l.integer.pc with
      | none => rw [hp] at hjo; cases hjo
      | some a =>
        rw [hp] at hjo
        have hcov := hjump l l' reach hl hx st
        unfold postV at hcov; rw [hp] at hcov
        exact step_congr_post st hp (flagBit_all _ hjo) (fun r hr => vLe_sound hcov r hr) miss ag

theorem deadWStepHypO_of_scan {E : SysEnv} {imgL : Image} {P : Dom} {s0 : NoCompiler.ISA.RV64.Mixed.State}
    {D : Dom} {Z : Word → Prop} {K : DeadMap} {S : StackMap} {Xd Xr Xj : List Word}
    {Dq : Dom} (hdead : deadOkXO imgL.fetch D Dq K Xd = true) (hjump : DeadJumpHyp E imgL P s0 K Xd)
    (hstack : stackOk imgL.fetch D K S Xr Xj = true) (hmiss : MissHypM E imgL P s0 D Z)
    (hrd : DeadStackReadHyp E imgL P s0 S Xr) (hjs : DeadStackJumpHyp E imgL P s0 S Xj) :
    DeadWStepHypO E imgL P s0 Dq Z K S := by
  intro l t l' reach hl hn hm hs ag st
  have hD : ¬ D.mem l.integer.pc := by
    cases hk : K.lookup l.integer.pc with
    | some ks => exact (deadOkXO_mem hdead hk hn).1
    | none =>
      cases hw : S.lookup l.integer.pc with
      | some W => exact (stackOk_mem hstack hw).1
      | none => simp [hk, hw] at hm
  -- the window part of the step's reads
  have missW : ∀ raw op, imgL.fetch l.integer.pc = some raw → decodeFetched raw = some op →
      ∀ e ∈ NoCompiler.ISA.RV64.Lowering.Mixed.evs (raw.1, op) l,
        MissesRd (fun x => inWin (wAt S l.integer.pc) (l.integer.reg Reg.sp) x) e := by
    intro raw op hf hd e he
    cases hw : S.lookup l.integer.pc with
    | none =>
      cases e with
      | rd a n => intro i _ h; rw [wAt_none hw] at h; exact inWin_nil h
      | wr => trivial
    | some W =>
      have hk := (stackOk_mem hstack hw).2 hs
      unfold stackStepOk at hk
      rw [hf] at hk; simp only at hk; rw [hd] at hk; simp only at hk
      cases hsp : spStep op with
      | none => rw [hsp] at hk; cases hk
      | some dd =>
        rw [hsp] at hk
        simp only [Bool.and_eq_true, Bool.or_eq_true] at hk
        rcases hk.1 with hx | hr
        · exact hrd l reach hl hx raw op hf hd e he
        · cases hL : rdSp op with
          | none => rw [hL] at hr; cases hr
          | some L =>
            rw [hL] at hr
            exact rdSp_miss hL (fun p hp i hi => rdOk_sound (List.all_eq_true.mp hr p hp) hi) e he
  have miss1 : ∀ raw op, imgL.fetch l.integer.pc = some raw → decodeFetched raw = some op →
      ∀ e ∈ NoCompiler.ISA.RV64.Lowering.Mixed.evs (raw.1, op) l, MissesRd (zW Z S l) e :=
    fun raw op hf hd e he => missesRd_or (hmiss l reach hl hD raw op hf hd e he) (missW raw op hf hd e he)
  obtain ⟨t', st', ag1⟩ := deadRegStepO hdead hjump reach hl hn hs miss1 ag st
  refine ⟨t', st', ⟨ag1.reg, ag1.flag, fun x hx => ?_, ag1.pc, ag1.aux⟩⟩
  simp only [zW, not_or] at hx
  by_cases h1 : zW Z S l x
  · rcases h1 with hz | hwin
    · exact absurd hz hx.1
    · cases hw : S.lookup l.integer.pc with
      | none => rw [wAt_none hw] at hwin; exact absurd hwin inWin_nil
      | some W =>
        have hk := (stackOk_mem hstack hw).2 hs
        have st0 := st
        cases st0 with
        | @exec raw op f d live allowed run =>
          by_cases hcase : ∃ c m r, wrSp op = some (c, m, r) ∧
              (vAt K l.integer.pc (some r) && vAt K l.integer.pc (some Reg.sp)) = true ∧
              (x - (l.integer.reg Reg.sp + c)).toNat < m
          · -- a byte the store writes: both write the same
            obtain ⟨c, m, r, hwr, hv, hin⟩ := hcase
            simp only [Bool.and_eq_true] at hv
            have st1 := st'
            cases st1 with
            | @exec raw' op' f' d' live' allowed' run' =>
              have hpc : t.integer.pc = l.integer.pc := (agV_pc ag).symm
              rw [hpc, f] at f'; cases f'
              rw [d] at d'; cases d'
              exact wrSp_agree run run' hwr (ag.reg (some Reg.sp) hv.2) (ag.reg (some r) hv.1) hin
          · exfalso
            apply hx.2
            unfold stackStepOk at hk
            rw [f] at hk; simp only at hk; rw [d] at hk; simp only at hk
            cases hsp : spStep op with
            | none => rw [hsp] at hk; cases hk
            | some dd =>
              rw [hsp] at hk
              simp only [Bool.and_eq_true, Bool.or_eq_true] at hk
              rcases hk.2 with hxj | hsucc
              · exact hjs l l' reach hl hxj st x hwin
              · cases hL : staticSuccs l.integer.pc raw.1 op with
                | none => rw [hL] at hsucc; cases hsucc
                | some L =>
                  rw [hL] at hsucc
                  have hq := step_succ st f d hL
                  have hle := List.all_eq_true.mp hsucc _ hq
                  rw [spStep_sound run hsp]
                  apply winLe_sound hle
                  apply inWin_shift
                  unfold cutW
                  cases hwr : wrSp op with
                  | none => exact hwin
                  | some cmr =>
                    obtain ⟨c, m, r⟩ := cmr
                    simp only
                    split
                    · next hv => exact cut_sound hwin (fun hin => hcase ⟨c, m, r, hwr, hv, hin⟩)
                    · exact hwin
  · exact ag1.mem x h1


/-! ## H-sys with a dead stack -/

theorem sysHypWO_of_regsE {E : SysEnv} {imgL imgR : Image} {P : Dom} {s0 : NoCompiler.ISA.RV64.Mixed.State}
    {foot : NoCompiler.ISA.RV64.State → Word → Prop} {regs : NoCompiler.ISA.RV64.State → List NoCompiler.Reg}
    {Z : Word → Prop} {D : Dom} {K : DeadMap} {S : StackMap} {Xd : List Word}
    (hloc : EnvRegs E foot regs) (hmiss : SysMissHyp E imgL P s0 foot Z)
    (hsd : SysDeadHyp E imgL P s0 regs K) (hss : SysStackHyp E imgL P s0 foot S)
    {Dq : Dom} (hdead : deadOkXO imgL.fetch D Dq K Xd = true)
    (hfetch : ∀ pc, imgL.fetch pc = some (.ordinary, 0x00000073) →
      imgL.fetch pc = imgR.fetch pc) :
    SysHypWO E imgL imgR P s0 Dq Z K S := by
  intro l r l' reach _ hn hf ag st
  rcases st with sm | ⟨_, hl, rfl⟩
  · exact absurd hf sm.notSyscall
  · have hfp := (agV_parts ag).2.2.2
    obtain ⟨hfw, hcov⟩ := hss l reach hl hf
    refine ⟨{r with integer := E.next r.integer}, .inr ⟨?_, ?_, rfl⟩, ?_⟩
    · rw [← agV_pc ag, ← hfetch _ hf]; exact hf
    · rw [← (agV_parts ag).2.2.1]; exact hl
    · have h1 := hloc.1 (zW Z S l) _ _ _ (agV_int ag)
        (fun x hx h => h.elim (hmiss l reach hf hl x hx) (hfw x hx)) (hsd l reach hl hf)
      refine agV_mono ?_ (agV_monoZ ?_ (agV_of h1 hfp))
      · intro x hx
        unfold vSt at hx
        split at hx
        · next hlv =>
          have hpc : (E.next l.integer).pc = l.integer.pc + 4 := hloc.2 _ hlv
          change vAt K (E.next l.integer).pc x = true at hx
          rw [hpc] at hx
          cases hk : K.lookup l.integer.pc with
          | none => rw [vAt_none hk]
          | some ks => exact vLe_sound ((deadOkXO_mem hdead hk hn).2.1 hf) x hx
        · cases hx
      · intro x hx
        rcases hx with hz | hw
        · exact Or.inl hz
        · exact Or.inr (hcov x hw)

end NoCompiler.Deployment.RV64
