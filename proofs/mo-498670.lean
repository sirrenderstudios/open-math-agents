import OMAStatements.S_mo_498670
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_498670.main := by
  intro k A _ _ _ eps hnil
  have hunit : ∀ a : A, eps a ≠ 0 → IsUnit a := by
    intro a ha
    have h1 : eps (1 - (eps a)⁻¹ • a) = 0 := by
      rw [map_sub, map_one, map_smul, smul_eq_mul, inv_mul_cancel₀ ha, sub_self]
    have h2 : IsUnit (1 - (1 - (eps a)⁻¹ • a)) := (hnil _ h1).isUnit_one_sub
    rw [sub_sub_cancel] at h2
    have h3 : a = algebraMap k A (eps a) * ((eps a)⁻¹ • a) := by
      rw [← Algebra.smul_def, smul_smul, mul_inv_cancel₀ ha, one_smul]
    rw [h3]
    exact ((IsUnit.mk0 _ ha).map (algebraMap k A)).mul h2
  haveI : Nontrivial A := ⟨⟨0, 1, fun h01 => by
    have h := congrArg eps h01
    rw [map_zero, map_one] at h
    exact zero_ne_one h⟩⟩
  refine ⟨IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_,
    fun a => ⟨fun h => (h.map eps).ne_zero, hunit a⟩⟩
  by_cases h : eps a = 0
  · exact Or.inr (hunit _ (by rw [map_sub, map_one, h, sub_zero]; exact one_ne_zero))
  · exact Or.inl (hunit a h)
