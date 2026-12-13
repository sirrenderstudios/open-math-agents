-- Upstream: statements/mo-446253.lean (declaration OMA.S_mo_446253.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_446253
import Mathlib

open OMA.S_mo_446253

theorem OMA.solution : type_of% @OMA.S_mo_446253.main := by
  intro G H _ _ _ π b
  refine ⟨fun g => Isometry.of_dist_eq fun v w => ?_, ?_, ?_⟩
  · rw [dist_add_right]
    exact (π g).dist_map v w
  · constructor
    · rintro ⟨h1, -⟩ g h
      have := h1 g h 0
      simp only [map_zero, zero_add] at this
      rw [this, add_comm]
    · intro hb
      constructor
      · intro g h v
        rw [hb, map_mul, map_add]
        show π g (π h v) + (b g + π g (b h)) = π g (π h v) + π g (b h) + b g
        abel
      · intro v
        have h11 := hb 1 1
        rw [mul_one, map_one] at h11
        have h0 : b 1 = 0 := by
          have h11' : b 1 = b 1 + b 1 := h11
          simpa using h11'
        rw [map_one, h0, add_zero]
        rfl
  · constructor
    · rintro ⟨v, hv⟩
      refine ⟨v, fun g => ?_⟩
      rw [eq_sub_iff_add_eq, add_comm]
      exact hv g
    · rintro ⟨v, hv⟩
      refine ⟨v, fun g => ?_⟩
      rw [hv g]
      abel
