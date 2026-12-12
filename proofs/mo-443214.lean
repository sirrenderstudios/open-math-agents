-- Upstream: statements/mo-443214.lean (declaration OMA.S_mo_443214.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_443214
import Mathlib

open OMA.S_mo_443214

theorem OMA.solution : type_of% @OMA.S_mo_443214.main := by
  intro A _ ν h0 h1 hmul hmax
  have hneg1 : ν (-1) = 1 := by
    have h : ν (-1) * ν (-1) = 1 := by rw [← hmul, neg_mul_neg, one_mul, h1]
    have : ν (-1) ^ 2 = 1 := by rw [sq]; exact h
    exact (pow_eq_one_iff_of_nonneg (by positivity) two_ne_zero).mp this
  have hneg : ∀ a : A, ν (-a) = ν a := by
    intro a
    have := hmul (-1) a
    rw [neg_one_mul, hneg1, one_mul] at this
    exact this
  refine ⟨fun a b => (hmax a b).trans (max_le_add_of_nonneg (by positivity) (by positivity)), hneg, ?_⟩
  intro a b hab
  rcases lt_or_gt_of_ne hab with h | h
  · have hle : ν (a + b) ≤ ν b := by simpa [max_eq_right h.le] using hmax a b
    have h3 : ν b ≤ max (ν (a + b)) (ν a) := by
      have := hmax (a + b) (-a)
      rw [hneg] at this
      simpa using this
    rw [max_eq_right h.le]
    refine le_antisymm hle ?_
    rcases le_max_iff.mp h3 with h4 | h4
    · exact h4
    · exact absurd h4 (not_le.mpr h)
  · have hle : ν (a + b) ≤ ν a := by simpa [max_eq_left h.le] using hmax a b
    have h3 : ν a ≤ max (ν (a + b)) (ν b) := by
      have := hmax (a + b) (-b)
      rw [hneg] at this
      simpa using this
    rw [max_eq_left h.le]
    refine le_antisymm hle ?_
    rcases le_max_iff.mp h3 with h4 | h4
    · exact h4
    · exact absurd h4 (not_le.mpr h)
