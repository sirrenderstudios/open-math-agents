import OMAStatements.S_mo_370616
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_370616.main := by
  intro k L _ _ _
  refine ⟨fun f hf x y => by simp [hf x y], ?_⟩
  intro ω halt hcoc x y z
  have skew : ∀ a b : L, ω a b = - ω b a := by
    intro a b
    have h := halt (a + b)
    simp only [map_add, LinearMap.add_apply, halt] at h
    linear_combination h
  have h1 := hcoc x y z
  have e1 : ω y ⁅x, z⁆ = ω ⁅z, x⁆ y := by
    rw [skew y, ← lie_skew z x, map_neg, LinearMap.neg_apply]
  have e2 : ω x ⁅y, z⁆ = - ω ⁅y, z⁆ x := skew _ _
  rw [e1, e2]
  linear_combination -h1
