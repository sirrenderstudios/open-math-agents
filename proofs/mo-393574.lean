-- Upstream: statements/mo-393574.lean (declaration OMA.S_mo_393574.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_393574
import Mathlib

open OMA.S_mo_393574

theorem OMA.solution : type_of% @OMA.S_mo_393574.main := by
  intro n
  have h1 : ∀ q : ℤ, (q - 1) * projPoly n q = q ^ (n + 1) - 1 := fun q => mul_geom_sum q (n + 1)
  refine ⟨h1, ?_, ?_⟩
  · simp [projPoly]
  · have h := h1 (-1)
    rcases Nat.even_or_odd n with he | ho
    · rw [if_pos he]
      have h2 : (-1 : ℤ) ^ (n + 1) = -1 := Odd.neg_one_pow he.add_one
      rw [h2] at h
      linarith
    · rw [if_neg (Nat.not_even_iff_odd.mpr ho)]
      have h2 : (-1 : ℤ) ^ (n + 1) = 1 := Even.neg_one_pow ho.add_one
      rw [h2] at h
      linarith
