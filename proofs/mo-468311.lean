import OMAStatements.S_mo_468311
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_468311.main := by
  intro k G _ _ H _ χ a
  intro ρ
  have key : ∀ h : H, MonoidAlgebra.single (a : G) (1 : k) *
      (MonoidAlgebra.single (h : G) (1 : k) * χ * MonoidAlgebra.single ((h : G)⁻¹) (1 : k))
      = (MonoidAlgebra.single ((a * h : H) : G) (1 : k) * χ *
          MonoidAlgebra.single (((a * h : H) : G)⁻¹) (1 : k)) *
        MonoidAlgebra.single (a : G) (1 : k) := by
    intro h
    rw [← mul_assoc, ← mul_assoc, MonoidAlgebra.single_mul_single,
      mul_assoc (_ * χ) _ (MonoidAlgebra.single (a : G) (1 : k)), MonoidAlgebra.single_mul_single]
    simp
  let F : H → MonoidAlgebra k G := fun h =>
    MonoidAlgebra.single (h : G) (1 : k) * χ * MonoidAlgebra.single ((h : G)⁻¹) (1 : k)
  have hρ : ρ = ∑ h : H, F h := rfl
  rw [hρ, Finset.mul_sum, Finset.sum_mul,
    ← Equiv.sum_comp (Equiv.mulLeft a) (fun h : H => F h * MonoidAlgebra.single (a : G) (1 : k))]
  exact Finset.sum_congr rfl fun h _ => key h
