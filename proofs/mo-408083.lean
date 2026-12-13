import OMAStatements.S_mo_408083
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_408083.main := by
  intro R L _ _ _ B hs hi C
  have hsk : ∀ x y z : L, B ⁅y, x⁆ z = -B ⁅x, y⁆ z := fun x y z => by
    rw [← lie_skew x y, map_neg, LinearMap.neg_apply, neg_neg]
  have hC : ∀ x y z : L, C x y z = B ⁅x, y⁆ z := fun _ _ _ => rfl
  have h1 : ∀ x y z : L, B ⁅x, z⁆ y = -B ⁅x, y⁆ z := fun x y z => by
    rw [hi x z y, hi x y z, ← lie_skew y z, map_neg, neg_neg]
  have h4 : ∀ x y z : L, B ⁅x, y⁆ z = B ⁅y, z⁆ x := fun x y z => by
    rw [hi x y z, hs x ⁅y, z⁆]
  refine ⟨fun x y z => ⟨?_, ?_, ?_, ?_, ?_⟩, fun x y => ⟨?_, ?_, ?_⟩, fun x y z w => ?_⟩
  · rw [hC, hC]; exact hsk x y z
  · rw [hC, hC]; exact h1 x y z
  · rw [hC, hC, h4 z y x]; exact hsk x y z
  · rw [hC, hC]; exact h4 x y z
  · rw [hC, hC, h4 x y z, h4 y z x]
  · rw [hC, lie_self, map_zero, LinearMap.zero_apply]
  · rw [hC, hi, lie_self, map_zero]
  · rw [hC, h1 x x y, lie_self, map_zero, LinearMap.zero_apply, neg_zero]
  · have hj : ⁅⁅x, y⁆, z⁆ + ⁅⁅y, z⁆, x⁆ + ⁅⁅z, x⁆, y⁆ = 0 := by
      have h := lie_jacobi x y z
      rw [← lie_skew ⁅x, y⁆ z, ← lie_skew ⁅y, z⁆ x, ← lie_skew ⁅z, x⁆ y, ← neg_add, ← neg_add,
        neg_eq_zero, ← h]
      abel
    rw [← LinearMap.add_apply, ← LinearMap.add_apply, ← map_add, ← map_add, hj, map_zero,
      LinearMap.zero_apply]
