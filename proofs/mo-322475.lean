-- Upstream: statements/mo-322475.lean (declaration OMA.S_mo_322475.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_322475
import Mathlib


open OMA.S_mo_322475

theorem OMA.solution : type_of% @OMA.S_mo_322475.main := by
  intro R L _ _ _ b
  have k1 : ∀ x : L, deformedBracket b x x = b x x := fun x => by simp [deformedBracket]
  have k2 : ∀ x y z : L, deformedBracket b x (deformedBracket b y z) + deformedBracket b y (deformedBracket b z x) + deformedBracket b z (deformedBracket b x y) = (⁅x, b y z⁆ + b x ⁅y, z⁆ + b x (b y z)) + (⁅y, b z x⁆ + b y ⁅z, x⁆ + b y (b z x)) + (⁅z, b x y⁆ + b z ⁅x, y⁆ + b z (b x y)) := fun x y z => by
    have h := lie_jacobi x y z
    simp only [deformedBracket, lie_add, map_add, LinearMap.add_apply]
    calc _ = (⁅x, ⁅y, z⁆⁆ + ⁅y, ⁅z, x⁆⁆ + ⁅z, ⁅x, y⁆⁆) + ((⁅x, b y z⁆ + b x ⁅y, z⁆ + b x (b y z)) + (⁅y, b z x⁆ + b y ⁅z, x⁆ + b y (b z x)) + (⁅z, b x y⁆ + b z ⁅x, y⁆ + b z (b x y))) := by abel
      _ = _ := by rw [h, zero_add]
  simp only [k1, k2]
