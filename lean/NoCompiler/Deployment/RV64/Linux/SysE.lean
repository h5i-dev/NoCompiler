import NoCompiler.Deployment.RV64.Liveness.DeadStackScan

/-! # H-sys with the images agreeing at the `ecall` words

`sysHypW_of_regsE`: `sysHypW_of_regs` needing the images to agree only where the original holds an
`ecall`, so the scanned domain need not cover every changed word (a region scanned as ordinary
code, such as requant under conv's maps). -/
namespace NoCompiler.Deployment.RV64
open NoCompiler.Rel
open NoCompiler NoCompiler.Machine NoCompiler.Rel NoCompiler.Rel.Replacement
open NoCompiler.ISA.RV64.Mixed (Image Width Operation decodeFetched)
open NoCompiler.ISA.RV64.Rel.Replacement.Context

/-- `sysHypW_of_regs` with the images agreeing only at the `ecall` words: the scanned domain `D`
    need not cover every changed word, only those holding an `ecall`. -/
theorem sysHypW_of_regsE {E : SysEnv} {imgL imgR : Image} {P : Dom} {s0 : NoCompiler.ISA.RV64.Mixed.State}
    {foot : NoCompiler.ISA.RV64.State → Word → Prop} {regs : NoCompiler.ISA.RV64.State → List NoCompiler.Reg}
    {Z : Word → Prop} {D : Dom} {K : DeadMap} {S : StackMap} {Xd : List Word}
    (hloc : EnvRegs E foot regs) (hmiss : SysMissHyp E imgL P s0 foot Z)
    (hsd : SysDeadHyp E imgL P s0 regs K) (hss : SysStackHyp E imgL P s0 foot S)
    (hdead : deadOkX imgL.fetch D K Xd = true)
    (hfetch : ∀ pc, imgL.fetch pc = some (.ordinary, 0x00000073) →
      imgL.fetch pc = imgR.fetch pc) :
    SysHypW E imgL imgR P s0 Z K S := by
  intro l r l' reach _ hf ag st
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
          | some ks => exact vLe_sound ((deadOkX_mem hdead hk).2.1 hf) x hx
        · cases hx
      · intro x hx
        rcases hx with hz | hw
        · exact Or.inl hz
        · exact Or.inr (hcov x hw)

end NoCompiler.Deployment.RV64
