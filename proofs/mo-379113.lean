import OMAStatements.S_mo_379113
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_379113.main := by
  intro ξ
  have h1 : ∀ x : ℝ, ‖Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ))‖ = 1 := by
    intro x; rw [Complex.norm_exp]; simp
  refine ⟨h1, fun ht => ?_⟩
  have h2 := ht.norm
  simp only [h1, norm_zero] at h2
  have := tendsto_nhds_unique h2 tendsto_const_nhds
  norm_num at this
