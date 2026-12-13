-- Upstream: statements/mo-404215.lean (declaration OMA.S_mo_404215.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_404215
import Mathlib

open OMA.S_mo_404215

theorem OMA.solution : type_of% @OMA.S_mo_404215.main := by
  intro G _ N _ hidx
  have hnorm : (innSubgroup N).Normal := by
    refine ⟨fun a ha φ => ?_⟩
    obtain ⟨n, rfl⟩ := ha
    refine ⟨φ n, ?_⟩
    ext x
    simp
  refine ⟨hnorm, fun g₁ g₂ h1 h2 => ?_⟩
  have hsq : ∀ g : G, g ∉ N → g ^ 2 ∈ N := fun g _ => Subgroup.sq_mem_of_index_two hidx g
  have hq : g₁⁻¹ * g₂ ∈ N := by
    rw [Subgroup.mul_mem_iff_of_index_two hidx]
    constructor
    · intro h; exact absurd (by simpa using h) h1
    · intro h; exact absurd h h2
  have hq' : g₂⁻¹ * g₁ ∈ N := by
    rw [Subgroup.mul_mem_iff_of_index_two hidx]
    constructor
    · intro h; exact absurd (by simpa using h) h2
    · intro h; exact absurd h h1
  refine ⟨hsq g₁ h1, hq, ?_, ?_⟩
  · refine QuotientGroup.eq.mpr ⟨⟨g₁⁻¹ * g₂, hq⟩, ?_⟩
    rw [eq_inv_mul_iff_mul_eq]
    ext n
    simp [conjOn, MulAut.conj_apply, mul_assoc] <;> group
  · rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    refine ⟨⟨g₁ ^ 2, hsq g₁ h1⟩, ?_⟩
    ext n
    simp [conjOn, pow_two, MulAut.conj_apply, mul_assoc]

