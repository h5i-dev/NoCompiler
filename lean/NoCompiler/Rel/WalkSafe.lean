import NoCompiler.Rel.WalkReuse
import NoCompiler.Rel.CallObsWalk

/-
Memory safety and equivalence in one theorem (review of PR #82, P0-2).

The walker compares `C[B]` with `C[B′]` under `Perm.top`: equivalence alone does not exclude a
`B′` that reads out of bounds without using the value. The type checker's Theorem D
(`Prog.check_sound`) gives memory safety, but per image. This file composes the two for a
candidate image `image b (segs.set k s')`, reusing the one-time typed check of the original:

* `fetch_set_out`: outside the replaced segment, the candidate image fetches like the original.
* `Fn.check_congr` / `Prog.check_congr`: the typed check of a function reads the image only at its
  own points, so the original's check of the unchanged functions holds on the candidate image
  (no kernel re-evaluation of `C`).
* `Prog.check_replace`: the original's whole-program check, with `B`'s record replaced by `B′`'s
  (same entry and signature, checked on its own segment), is a whole-program check of the
  candidate; `Prog.env_replace`: the environment (signatures and domains) is unchanged.
* `safe_set`: every function of the candidate image meets its signature (Theorem D).
* `SafeFrom` / `safeFrom_of_meets`: for a `main` that never returns, every state a walker run
  reaches (any environment) has a step allowed by `main`'s permission, and every step it takes is
  such a step: no out-of-bounds access, no stuck state, on the very runs `walk_total` compares.
* `safe_equiv_set`: **the joint theorem**: from `CtxOk` and the original's typed check (one time),
  and the candidate's own facts (its typed check, its box), the candidate is safe from every
  admitted start of `main` (`Meets` and `SafeFrom`) and, in every environment, every finished run
  of the original is matched by a finished run of the candidate with the same exit and events.
-/
namespace NoCompiler.Typed

/-! ## The typed check reads the image only at the function's points -/

theorem Fn.instr_congr (f : Fn) {c c' : Code} {k : Nat}
    (h : c.instr (f.pcOf k) = c'.instr (f.pcOf k)) : f.instr c k = f.instr c' k := by
  unfold Fn.instr
  rw [Code.instrK_eq, Code.instrK_eq, h]

theorem Fn.check_congr (f : Fn) {c c' : Code}
    (h : ∀ k < f.size, c.instr (f.pcOf k) = c'.instr (f.pcOf k)) : f.check c = f.check c' := by
  have e : (List.range f.size).all (f.instr c) = (List.range f.size).all (f.instr c') := by
    apply Bool.eq_iff_iff.2
    simp only [List.all_eq_true, List.mem_range]
    exact ⟨fun H k hk => (f.instr_congr (h k hk)) ▸ H k hk,
      fun H k hk => (f.instr_congr (h k hk)).symm ▸ H k hk⟩
  unfold Fn.check; rw [e]

theorem Prog.check_append (c : Code) : ∀ (E : Typed.Env) (pre rest : List Fn),
    Prog.check c E (pre ++ rest) = (Prog.check c E pre && Prog.check c (Prog.env E pre) rest)
  | _, [], _ => by simp [Prog.check, Prog.env]
  | E, f :: fs, rest => by
    simp only [List.cons_append, Prog.check, Prog.env]
    rw [Prog.check_append c _ fs rest]
    simp only [Bool.and_assoc]

theorem Prog.check_congr {c c' : Code} : ∀ (E : Typed.Env) (fs : List Fn),
    (∀ f ∈ fs, ∀ k < f.size, c.instr (f.pcOf k) = c'.instr (f.pcOf k)) →
    Prog.check c E fs = Prog.check c' E fs
  | _, [], _ => rfl
  | E, f :: fs, h => by
    simp only [Prog.check]
    rw [f.check_congr (h f (List.mem_cons_self ..)),
      Prog.check_congr _ fs (fun g hg => h g (List.mem_cons_of_mem _ hg))]

theorem Prog.env_append : ∀ (E : Typed.Env) (pre rest : List Fn),
    Prog.env E (pre ++ rest) = Prog.env (Prog.env E pre) rest
  | _, [], _ => rfl
  | E, f :: fs, rest => by simp only [List.cons_append, Prog.env]; exact Prog.env_append _ fs rest

/-- Replacing `B`'s record by `B′`'s (same entry, signature and domain) keeps the environment. -/
theorem Prog.env_replace {E : Typed.Env} {pre post : List Fn} {fB fB' : Fn}
    (hsig : fB'.sig = fB.sig) (hent : fB'.entry = fB.entry)
    (hdom : fB'.domIn (Prog.env E pre) = fB.domIn (Prog.env E pre)) :
    Prog.env E (pre ++ fB' :: post) = Prog.env E (pre ++ fB :: post) := by
  rw [Prog.env_append, Prog.env_append]
  simp only [Prog.env]
  rw [hsig, hent, hdom]

/-- **The candidate's whole-program check** from the original's, with `B` replaced by `B′`
    (checked on the candidate image) and the unchanged functions read at the same words. -/
theorem Prog.check_replace {c c' : Code} {E : Typed.Env} {pre post : List Fn} {fB fB' : Fn}
    (h : Prog.check c E (pre ++ fB :: post) = true)
    (hB' : (fB'.check c' && !fB'.sig.isPartial && fB'.callsOk (Prog.env E pre)) = true)
    (hsig : fB'.sig = fB.sig) (hent : fB'.entry = fB.entry)
    (hdom : fB'.domIn (Prog.env E pre) = fB.domIn (Prog.env E pre))
    (same : ∀ f ∈ pre ++ post, ∀ k < f.size, c.instr (f.pcOf k) = c'.instr (f.pcOf k)) :
    Prog.check c' E (pre ++ fB' :: post) = true := by
  rw [Prog.check_append] at h ⊢
  simp only [Prog.check, Bool.and_eq_true] at h ⊢
  obtain ⟨hpre, ⟨_, hpost⟩⟩ := h
  simp only [Bool.and_eq_true] at hB'
  refine ⟨?_, hB', ?_⟩
  · rw [← Prog.check_congr E pre (fun f hf => same f (List.mem_append_left _ hf))]; exact hpre
  · rw [hsig, hent, hdom,
      ← Prog.check_congr _ post (fun f hf => same f (List.mem_append_right _ hf))]
    exact hpost

end NoCompiler.Typed

namespace NoCompiler.Rel.Walk
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Agree NoCompiler.Typed

/-! ## The candidate image outside the replaced segment -/

theorem fetch_set_out : ∀ (segs : List Seg) (b : Word) (room : Nat), room < 2 ^ 64 →
    laid b room segs = true → AllP (fun s => s.words.size = s.n) segs →
    ∀ (k : Nat) (s0 s' : Seg), segs[k]? = some s0 → s'.base = s0.base → s'.n = s0.n →
      s'.words.size = s'.n → ∀ pc, ¬ (pc - s0.base).toNat < 4 * s0.n →
      (image b (segs.set k s')).fetch pc = (image b segs).fetch pc
  | [], _, _, _, _, _, k, _, _, h, _, _, _, _, _ => by simp at h
  | s1 :: rest, b, room, hr, hl, ⟨sz1, szs⟩, k, s0, s', h, hb, hn, hsz, pc, hout => by
    simp only [laid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hl
    obtain ⟨⟨hb1, hn1⟩, hl⟩ := hl
    cases k with
    | zero =>
      simp at h; subst h; subst hb1
      unfold image Code.fetch
      simp only [List.set_cons_zero, flatW]
      split
      · rw [Array.getElem?_append_right (by rw [hsz, hn]; omega),
          Array.getElem?_append_right (by rw [sz1]; omega), hsz, hn, sz1]
      · rfl
    | succ j =>
      simp only [List.getElem?_cons_succ] at h
      simp only [List.set_cons_succ]
      have ih := fetch_set_out rest _ _ (by omega) hl szs j s0 s' h hb hn hsz pc hout
      unfold image Code.fetch at ih ⊢
      simp only [flatW] at ih ⊢
      split
      · rename_i hm
        by_cases hin : (pc - b).toNat / 4 < s1.words.size
        · rw [Array.getElem?_append_left hin, Array.getElem?_append_left hin]
        · rw [Array.getElem?_append_right (by omega), Array.getElem?_append_right (by omega)]
          have h4 : (BitVec.ofNat 64 (4 * s1.n)).toNat = 4 * s1.n := by
            rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
          have ge : 4 * s1.n ≤ (pc - b).toNat := by rw [sz1] at hin; omega
          have eo : (pc - (b + BitVec.ofNat 64 (4 * s1.n))).toNat = (pc - b).toNat - 4 * s1.n := by
            have e : pc - (b + BitVec.ofNat 64 (4 * s1.n)) = (pc - b) - BitVec.ofNat 64 (4 * s1.n) := by
              bv_omega
            rw [e, BitVec.toNat_sub_of_le (by rw [BitVec.le_def, h4]; exact ge), h4]
          rw [eo] at ih
          have hm' : ((pc - b).toNat - 4 * s1.n) % 4 = 0 := by omega
          simp only [hm', ↓reduceIte] at ih
          have hd : ((pc - b).toNat - 4 * s1.n) / 4 = (pc - b).toNat / 4 - s1.words.size := by
            rw [sz1]; omega
          rw [hd] at ih
          rw [sz1] at ih ⊢
          exact ih
      · rfl

/-- Outside the replaced segment's bytes, a candidate decodes like the original. -/
theorem instr_set_out {b : Word} {segs : List Seg} {k : Nat} {s0 s' : Seg}
    (lay : laid b (2 ^ 64 - 1) segs = true) (sz : AllP (fun s => s.words.size = s.n) segs)
    (hk : segs[k]? = some s0) (hb : s'.base = s0.base) (hn : s'.n = s0.n)
    (hsz : s'.words.size = s'.n) :
    ∀ pc, ¬ Dom.mem [(s0.base, 4 * s0.n)] pc →
      (image b (segs.set k s')).instr pc = (image b segs).instr pc := by
  intro pc hpc
  have hout : ¬ (pc - s0.base).toNat < 4 * s0.n := by
    intro h; apply hpc
    simp only [Dom.mem, List.any_cons, List.any_nil, Bool.or_false, decide_eq_true_eq]; exact h
  unfold Code.instr
  rw [fetch_set_out segs b _ (by decide) lay sz k s0 s' hk hb hn hsz pc hout]

/-! ## The candidate image is typed -/

theorem pcOf_in_seg {f : Fn} {s : Seg} (he : f.entry = s.base) (hn : f.size ≤ s.n)
    (h64 : 4 * s.n < 2 ^ 64) {k : Nat} (hk : k < f.size) : Dom.mem [(s.base, 4 * s.n)] (f.pcOf k) := by
  simp only [Dom.mem, List.any_cons, List.any_nil, Bool.or_false, decide_eq_true_eq]
  unfold Fn.pcOf
  rw [he, show s.base + BitVec.ofNat 64 (4 * k) - s.base = BitVec.ofNat 64 (4 * k) by bv_omega,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

section
variable {b : Word} {segs : List Seg} {k : Nat} {sB : Seg} {T : Tab}
  {find : Word → Option (Seg × Nat)} {start : Word}

theorem CtxOk.n64 (C : CtxOk b segs k sB T find start) : 4 * sB.n < 2 ^ 64 := by
  have := laid_pos segs b _ (by decide) C.lay k sB C.hk
  omega

/-- **Theorem D for the candidate image**, from the original's whole-program check (one time) and
    `B′`'s check on its own segment. `apart`: the unchanged functions' code misses `B`'s segment
    (Bool, on the original). -/
theorem safe_set (C : CtxOk b segs k sB T find start) {s' : Seg} (hb : s'.base = sB.base)
    (hn : s'.n = sB.n) (hsz : s'.words.size = s'.n) {pre post : List Fn} {fB fB' : Fn}
    (hchk : Prog.check (image b segs) [] (pre ++ fB :: post) = true)
    (apart : (pre ++ post).all (fun f => f.apartFrom [(sB.base, 4 * sB.n)] f.size) = true)
    (chkB' : fB'.check s'.code = true) (hp' : fB'.sig.isPartial = false)
    (hcalls : fB'.callsOk (Prog.env [] pre) = true)
    (hsig : fB'.sig = fB.sig) (hent : fB'.entry = fB.entry) (hentB : fB.entry = sB.base)
    (hsize : fB'.size ≤ sB.n) (hdom : fB'.domIn (Prog.env [] pre) = fB.domIn (Prog.env [] pre))
    (TE : TokEnv) :
    ∀ e ∈ Prog.env [] (pre ++ fB :: post), Meets (image b (segs.set k s')) e.2.2 e.1 TE e.2.1 := by
  have h64 := C.n64
  have chk' : fB'.check (image b (segs.set k s')) = true := by
    rw [fB'.check_congr (c' := s'.code) fun j hj => ?_]
    · exact chkB'
    · have hin := pcOf_in_seg (f := fB') (s := s') (by rw [hent, hentB, hb]) (by rw [hn]; exact hsize)
        (by rw [hn]; exact h64) hj
      rw [hb, hn] at hin
      rw [← C.hD] at hin
      have := C.aR hb hn hsz _ hin
      exact this
  have hck := Prog.check_replace (c' := image b (segs.set k s')) (E := []) (pre := pre)
    (post := post) hchk (by rw [chk', hp', hcalls]; rfl) hsig hent hdom
    (fun f hf j hj => (instr_set_out C.lay C.sz C.hk hb hn hsz _
      (Typed.Fn.apart_sound (of_decide_eq_true (by
        have := List.all_eq_true.1 apart f hf
        simpa using this)) hj)).symm)
  rw [← Prog.env_replace hsig hent hdom]
  exact Prog.check_sound_closed hck

end

/-! ## Safety on the walker's runs -/

/-- Every state a run of `W` from `s0` reaches (any environment) has a step allowed by `P`, and
    every step it takes is allowed by `P`. -/
def SafeFrom (W : Code) (P : Perm) (s0 : State) : Prop :=
  ∀ (Env : Walk.Env) u, Walk.Reach Env W s0 u →
    (u.exit = none → ∃ u', Step W P u u') ∧ ∀ u', StepE Env W Perm.top u u' → Step W P u u'

/-- `SafeFrom` for a `main` that meets its signature and never returns (`post = false`). -/
theorem safeFrom_of_meets {W : Code} {Dm : Dom} {em : Word} {TE : TokEnv} {σ : Sig}
    (hM : Meets W Dm em TE σ) (hnr : σ.post = .ff) {s0 : State} {a : Val × TokFp}
    (he : Entry Dm em s0) (hpre : (σ.spec TE).pre a s0) :
    SafeFrom W ((σ.spec TE).perm a s0) s0 := by
  have hQ : ∀ m, (Final Dm m ∧ (σ.spec TE).Done a s0 m) → m.exit ≠ none := by
    rintro m ⟨-, hd | hd⟩
    · obtain ⟨-, -, -, hpost⟩ := hd
      obtain ⟨ι', F', -, -, hph, -⟩ := hpost
      rw [hnr] at hph
      simp [Constr.holds, Constr.eval] at hph
    · exact hd.1
  intro Env u hu
  obtain ⟨-, hR⟩ := steps_of_reach (Env := Env) hQ (hM a s0 he hpre) u hu
  cases hR with
  | done hq =>
    refine ⟨fun hx => absurd hx (hQ _ hq), fun u' st => ?_⟩
    obtain ⟨_, _, _, live⟩ := st.1.instrOk
    exact absurd live (hQ _ hq)
  | step _ hex _ =>
    obtain ⟨u₁, h₁⟩ := hex
    exact ⟨fun _ => ⟨u₁, h₁⟩, fun u' st => h₁.restrict st.1⟩

/-! ## The joint theorem -/

section
variable {b : Word} {segs : List Seg} {k : Nat} {sB : Seg} {T : Tab}
  {find : Word → Option (Seg × Nat)} {start : Word}

/-- **Memory safety and total equivalence of `C[B′]`**, for a candidate segment `s'` of `B`'s
    base and size. One-time facts about the original: `CtxOk`, its whole-program typed check
    `hchk` (`main` in its environment, never returning), `apart`. Per candidate: `B′`'s typed
    check on its own segment with `B`'s signature, its words (size, no ECALL), and its box (`B`
    vs `B′`, `box`/`boxT`, from the relational checker). From every admitted start `s0` of `main`:

    * `Meets`: the candidate's `main` meets its signature (Theorem D on the candidate image);
    * `SafeFrom`: every walker run of the candidate stays within `main`'s permission;
    * in every environment, every finished run of the original is matched by a finished run of
      the candidate with the same exit and events. -/
theorem safe_equiv_set (C : CtxOk b segs k sB T find start) {s' : Seg} (hb : s'.base = sB.base)
    (hn : s'.n = sB.n) (hsz : s'.words.size = s'.n)
    (noEc : s'.words.toList.all (fun w => decode w != some .ecall) = true)
    {pre post : List Fn} {fB fB' : Fn}
    (hchk : Prog.check (image b segs) [] (pre ++ fB :: post) = true)
    (apart : (pre ++ post).all (fun f => f.apartFrom [(sB.base, 4 * sB.n)] f.size) = true)
    {em : Word} {σm : Sig} {Dm : Dom} (hmain : (em, σm, Dm) ∈ Prog.env [] (pre ++ fB :: post))
    (hnr : σm.post = .ff)
    (chkB' : fB'.check s'.code = true) (hp' : fB'.sig.isPartial = false)
    (hcalls : fB'.callsOk (Prog.env [] pre) = true)
    (hsig : fB'.sig = fB.sig) (hent : fB'.entry = fB.entry) (hentB : fB.entry = sB.base)
    (hsize : fB'.size ≤ sB.n) (hdom : fB'.domIn (Prog.env [] pre) = fB.domIn (Prog.env [] pre))
    (TE : TokEnv) {s0 : State} {a : Val × TokFp} (he : Entry Dm em s0)
    (hpre : (σm.spec TE).pre a s0) (hs0 : s0.pc = start)
    (indirect : ∀ (E : Walk.Env) u u' rd rs off, Reach E (image b segs) s0 u → T.cov u.pc = true →
      (image b segs).instr u.pc = some (.jalr rd rs off) → StepE E (image b segs) Perm.top u u' →
      u'.pc ∈ T.J u.pc)
    (box : ∀ (E : Walk.Env) uE t m mR, CallIn E (image b segs) s0 uE → uE.pc = T.e → uE.exit = none →
      AgreeZ T.Ein ⟨uE.reg 2 - BitVec.ofNat 64 T.Zin, T.Zin⟩ uE t → ¬ T.D.mem (uE.reg Reg.ra) →
      aligned (uE.reg Reg.ra) 4 →
      Rel.Run sB.code T.D uE m → Rel.Run s'.code T.D t mR →
      m.exit = mR.exit ∧ m.trace = mR.trace ∧
        (m.exit = none → AgreeZ T.Eret ⟨uE.reg 2 - BitVec.ofNat 64 T.Zret, T.Zret⟩ m mR ∧
          m.pc = uE.reg Reg.ra ∧ Preserved uE m))
    (boxT : ∀ (E : Walk.Env) uE t m, CallIn E (image b segs) s0 uE → uE.pc = T.e → uE.exit = none →
      AgreeZ T.Ein ⟨uE.reg 2 - BitVec.ofNat 64 T.Zin, T.Zin⟩ uE t → ¬ T.D.mem (uE.reg Reg.ra) →
      aligned (uE.reg Reg.ra) 4 →
      Rel.Run sB.code T.D uE m → ∃ mR, Rel.Run s'.code T.D t mR) :
    Meets (image b (segs.set k s')) Dm em TE σm ∧
    SafeFrom (image b (segs.set k s')) ((σm.spec TE).perm a s0) s0 ∧
    ∀ (E : Walk.Env) {l : State}, Core.Run (StepE E (image b segs) Perm.top) Live s0 l →
      ∃ r, Core.Run (StepE E (image b (segs.set k s')) Perm.top) Live s0 r ∧
        l.exit = r.exit ∧ l.trace = r.trace := by
  have hM := safe_set C hb hn hsz hchk apart chkB' hp' hcalls hsig hent hentB hsize hdom TE _ hmain
  exact ⟨hM, safeFrom_of_meets hM hnr he hpre,
    fun E _ runL => walk_total_set C hb hn hsz noEc hs0 (indirect E) (box E) (boxT E) runL⟩

end

end NoCompiler.Rel.Walk
