-- Upstream: statements/mo-322475.lean (declaration OMA.S_mo_322475.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_322475
import Mathlib

open OMA.S_mo_322475

theorem OMA.solution : type_of% @OMA.S_mo_322475.main := by
  intro R L _ _ _ b
  have key : ∀ x y z : L,
      deformedBracket b x (deformedBracket b y z) +
      deformedBracket b y (deformedBracket b z x) +
      deformedBracket b z (deformedBracket b x y) =
      (⁅x, b y z⁆ + b x ⁅y, z⁆ + b x (b y z)) +
      (⁅y, b z x⁆ + b y ⁅z, x⁆ + b y (b z x)) +
      (⁅z, b x y⁆ + b z ⁅x, y⁆ + b z (b x y)) := by
    intro x y z
    have j : ⁅x, ⁅y, z⁆⁆ = -⁅y, ⁅z, x⁆⁆ - ⁅z, ⁅x, y⁆⁆ := by
      have h := lie_jacobi x y z
      rw [← sub_eq_zero, ← h]
      abel
    simp only [deformedBracket, lie_add, map_add]
    rw [j]
    abel
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun x => by simpa [deformedBracket] using h1 x, fun x y z => ?_⟩
    rw [← key]
    exact h2 x y z
  · rintro ⟨h1, h2⟩
    refine ⟨fun x => by simp [deformedBracket, h1], fun x y z => ?_⟩
    rw [key]
    exact h2 x y z
