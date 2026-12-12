-- Upstream: statements/mo-377119.lean (declaration OMA.S_mo_377119.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_377119
import Mathlib

open OMA.S_mo_377119

theorem OMA.solution : type_of% @OMA.S_mo_377119.main := by
  intro A X _ _ _ x G
  constructor
  · rintro ⟨hi, hs⟩ y
    obtain ⟨a, rfl⟩ := MulAction.exists_smul_eq A x y
    obtain ⟨⟨g, s⟩, hgs⟩ := hs a
    have hs2 : (s : A) • x = x := MulAction.mem_stabilizer_iff.mp s.2
    simp only at hgs
    refine ⟨g, ?_, ?_⟩
    · rw [← hgs, mul_smul, hs2]
    · intro g' hg'
      have hmem : ((g : A)⁻¹ * g') ∈ MulAction.stabilizer A x := by
        rw [MulAction.mem_stabilizer_iff, mul_smul, hg', ← hgs, mul_smul, hs2, inv_smul_smul]
      have := @hi (g', 1) (g, ⟨_, hmem⟩) (by simp)
      exact (Prod.ext_iff.mp this).1
  · intro h
    constructor
    · rintro ⟨g1, s1⟩ ⟨g2, s2⟩ he
      simp only at he
      have e1 : (g1 : A) • x = (g2 : A) • x := by
        have := congrArg (· • x) he
        simpa [mul_smul, MulAction.mem_stabilizer_iff.mp s1.2, MulAction.mem_stabilizer_iff.mp s2.2] using this
      obtain ⟨g0, -, hu⟩ := h ((g1 : A) • x)
      have hg : g1 = g2 := (hu g1 rfl).trans (hu g2 e1.symm).symm
      subst hg
      have : (s1 : A) = s2 := mul_left_cancel he
      exact Prod.ext rfl (Subtype.ext this)
    · intro a
      obtain ⟨g, hg, -⟩ := h (a • x)
      refine ⟨(g, ⟨(g : A)⁻¹ * a, ?_⟩), ?_⟩
      · rw [MulAction.mem_stabilizer_iff, mul_smul, ← hg, inv_smul_smul]
      · simp
