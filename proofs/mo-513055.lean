import OMAStatements.S_mo_513055
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_513055.main := by
  intro A _ u a ε he hu hv ha
  have he' : ∀ x : A, x * ε * ε = 0 := fun x => by rw [mul_assoc, he, mul_zero]
  have hu' : ∀ x : A, x * ε * (u : A) = x * (u : A) * ε := fun x => by
    rw [mul_assoc, ← hu, mul_assoc]
  have hv' : ∀ x : A, x * ε * (u⁻¹ : Aˣ).val = x * (u⁻¹ : Aˣ).val * ε := fun x => by
    rw [mul_assoc, ← hv, mul_assoc]
  have ha' : ∀ x : A, x * ε * a = x * a * ε := fun x => by rw [mul_assoc, ← ha, mul_assoc]
  have h1 : ((u : A) + a * ε) * ((u⁻¹ : Aˣ).val - (u⁻¹ : Aˣ).val * a * (u⁻¹ : Aˣ).val * ε) = 1 := by
    simp only [mul_add, add_mul, mul_sub, sub_mul, ← mul_assoc, he', hu', hv', ha', ← hu, ← hv, ← ha,
      he, Units.mul_inv, Units.inv_mul, Units.mul_inv_cancel_right, Units.inv_mul_cancel_right,
      one_mul, mul_one, sub_zero, zero_mul, mul_zero]
    try abel
  have h2 : ((u⁻¹ : Aˣ).val - (u⁻¹ : Aˣ).val * a * (u⁻¹ : Aˣ).val * ε) * ((u : A) + a * ε) = 1 := by
    simp only [mul_add, add_mul, mul_sub, sub_mul, ← mul_assoc, he', hu', hv', ha', ← hu, ← hv, ← ha,
      he, Units.mul_inv, Units.inv_mul, Units.mul_inv_cancel_right, Units.inv_mul_cancel_right,
      one_mul, mul_one, sub_zero, zero_mul, mul_zero]
    try abel
  have h3 : (1 + a * ε) * (1 - a * ε) = 1 := by
    simp only [mul_add, add_mul, mul_sub, sub_mul, ← mul_assoc, he', ha', ← ha,
      he, one_mul, mul_one, sub_zero, zero_mul, mul_zero]
    try abel
  have h4 : (1 - a * ε) * (1 + a * ε) = 1 := by
    simp only [mul_add, add_mul, mul_sub, sub_mul, ← mul_assoc, he', ha', ← ha,
      he, one_mul, mul_one, sub_zero, zero_mul, mul_zero]
    try abel
  exact ⟨⟨h1, h2, ⟨⟨_, _, h1, h2⟩, rfl⟩⟩, h3, h4, ⟨⟨_, _, h3, h4⟩, rfl⟩⟩
