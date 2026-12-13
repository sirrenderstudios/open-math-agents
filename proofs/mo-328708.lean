import OMAStatements.S_mo_328708
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_328708.main := by
  intro H _ _ D hD
  have hre : ∀ x : H, RCLike.re (inner ℂ (D x) (Complex.I • x)) = 0 := by
    intro x
    have h1 : inner ℂ (D x) x = (starRingEnd ℂ) (inner ℂ (D x) x) := by
      rw [inner_conj_symm]; exact hD x x
    have h2 : (inner ℂ (D x) x).im = 0 := by
      have := congrArg Complex.im h1
      rw [Complex.conj_im] at this; linarith
    rw [inner_smul_right]; simp [h2]
  have h1 : ∀ x : H, ‖D x + Complex.I • x‖ ^ 2 = ‖D x‖ ^ 2 + ‖x‖ ^ 2 := by
    intro x
    rw [@norm_add_sq ℂ, hre x, norm_smul]; simp
  have h2 : ∀ x : H, ‖x‖ ≤ ‖D x + Complex.I • x‖ := by
    intro x
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [h1 x]
    exact le_add_of_nonneg_left (sq_nonneg _)
  refine ⟨h1, h2, fun x y hxy => ?_⟩
  have h3 := h2 (x - y)
  have h5 : D x + Complex.I • x = D y + Complex.I • y := hxy
  have h4 : D (x - y) + Complex.I • (x - y) = 0 := by
    rw [map_sub, smul_sub, sub_add_sub_comm, h5, sub_self]
  rw [h4, norm_zero] at h3
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h3)
