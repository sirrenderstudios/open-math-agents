-- Upstream: statements/mo-446253.lean (declaration OMA.S_mo_446253.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_446253
import Mathlib

open OMA.S_mo_446253

theorem OMA.solution : type_of% @OMA.S_mo_446253.main := by
  intro G H _ _ _ π b
  refine ⟨?_, ?_, ?_⟩
  · intro g
    apply Isometry.of_dist_eq
    intro x y
    simp
  · constructor
    · rintro ⟨hA, hB⟩ g h
      have h1 := hB 0
      simp at h1
      have := hA g h 0
      simp [h1] at this
      rw [this]; abel
    · intro hc
      have h11 := hc 1 1
      simp at h11
      have hb1 : b 1 = 0 := by
        have : b 1 + b 1 = b 1 + 0 := by rw [← h11]
        exact add_left_cancel this
      refine ⟨?_, ?_⟩
      · intro g h v
        rw [hc g h]
        simp
        abel
      · intro v; simp [hb1]
  · constructor
    · rintro ⟨v, hv⟩
      exact ⟨v, fun g => eq_sub_of_add_eq' (hv g)⟩
    · rintro ⟨v, hv⟩
      exact ⟨v, fun g => by rw [hv g]; abel⟩
