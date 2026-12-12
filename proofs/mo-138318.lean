-- Upstream: statements/mo-138318.lean (declaration OMA.S_mo_138318.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_138318
import Mathlib

open OMA.S_mo_138318

theorem OMA.solution : type_of% @OMA.S_mo_138318.main := by
  intro A _ _ _ _ x y hx hy T
  have hT : star T = x - Complex.I • y := by
    simp [T, star_add, star_smul, hx, hy, sub_eq_add_neg]
  have e1 : x = ((2 : ℂ)⁻¹) • (T + star T) := by
    rw [hT]; simp only [T]
    rw [show x + Complex.I • y + (x - Complex.I • y) = (2:ℂ) • x by rw [two_smul]; abel, smul_smul]
    simp
  have e2 : y = (-(Complex.I / 2)) • (T - star T) := by
    rw [hT]; simp only [T]
    rw [show x + Complex.I • y - (x - Complex.I • y) = (2 * Complex.I) • y by rw [mul_smul, two_smul]; abel]
    rw [smul_smul]
    have : (-(Complex.I / 2)) * (2 * Complex.I) = 1 := by
      field_simp; simp [Complex.I_sq]
    rw [this, one_smul]
  refine ⟨e1, e2, ?_⟩
  apply le_antisymm
  · rw [StarAlgebra.adjoin_le_iff]
    set S := StarAlgebra.adjoin ℂ ({T} : Set A) with hS
    have hTm : T ∈ S := StarAlgebra.subset_adjoin _ _ rfl
    have hsT : star T ∈ S := star_mem hTm
    intro z hz
    rcases hz with rfl | rfl
    · rw [e1]; exact SMulMemClass.smul_mem _ (add_mem hTm hsT)
    · rw [e2]; exact SMulMemClass.smul_mem _ (sub_mem hTm hsT)
  · rw [StarAlgebra.adjoin_le_iff]
    set S := StarAlgebra.adjoin ℂ ({x, y} : Set A) with hS
    have hxm : x ∈ S := StarAlgebra.subset_adjoin _ _ (by simp)
    have hym : y ∈ S := StarAlgebra.subset_adjoin _ _ (by simp)
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    subst hz
    exact add_mem hxm (SMulMemClass.smul_mem _ hym)
