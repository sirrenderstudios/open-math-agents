import OMAStatements.S_mo_322844
import Mathlib

open OMA.S_mo_322844

theorem OMA.solution : type_of% @OMA.S_mo_322844.main := by
  intro H _ Γ _ f
  have hdef : ∀ x y : H, automorphicKernel Γ f x y = ∑ γ : Γ, f (x⁻¹ * (γ : H) * y) :=
    fun _ _ => rfl
  refine ⟨fun γ₁ γ₂ x y => ?_, fun hf x y => ?_⟩
  · rw [hdef, hdef]
    refine Fintype.sum_equiv ((Equiv.mulLeft γ₁⁻¹).trans (Equiv.mulRight γ₂)) _ _ (fun γ => ?_)
    congr 1
    simp only [Equiv.trans_apply, Equiv.coe_mulLeft, Equiv.coe_mulRight, Subgroup.coe_mul,
      Subgroup.coe_inv, mul_inv_rev]
    group
  · rw [hdef, hdef, star_sum]
    refine Fintype.sum_equiv (Equiv.inv Γ) _ _ (fun γ => ?_)
    rw [← hf]
    congr 1
    simp only [Equiv.inv_apply, Subgroup.coe_inv, mul_inv_rev, inv_inv]
    group
