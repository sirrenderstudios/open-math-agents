import OMAStatements.S_mo_280467
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_280467.main := by
  intro A _ a
  have h : (-1 : ℝ) ∉ spectrum ℝ (star a * a) := fun hm => by
    have := spectrum_star_mul_self_nonneg (b := a) (-1) hm
    linarith
  rw [spectrum.mem_iff, not_not] at h
  have h2 : (algebraMap ℝ A) (-1) - star a * a = -(1 + star a * a) := by
    simp; abel
  rw [h2] at h
  have h3 := h.neg
  rwa [neg_neg] at h3
