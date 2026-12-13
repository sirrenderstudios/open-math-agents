import OMAStatements.S_mo_77039
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_77039.main := by
  refine ⟨fun G _ h x y => ?_, fun A _ h =>
    ⟨AddCommGroup.zmodModule (n := 2) (fun x => by rw [two_nsmul]; exact h x)⟩⟩
  have hx : ∀ z : G, z⁻¹ = z := fun z => inv_eq_of_mul_eq_one_left (h z)
  calc x * y = (x * y)⁻¹ := (hx _).symm
    _ = y⁻¹ * x⁻¹ := mul_inv_rev x y
    _ = y * x := by rw [hx, hx]
