import OMAStatements.S_mo_359135
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_359135.main := by
  intro H _ _ A z hA hz
  have him : 0 < |z.im| := abs_pos.2 hz
  have e : ∀ v : H, inner ℂ v v = ((‖v‖ ^ 2 : ℝ) : ℂ) := fun v => by
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  have key : ∀ v : H, |z.im| * ‖v‖ ≤ ‖A v - z • v‖ := by
    intro v
    have h1 : (inner ℂ v (A v - z • v)).im = -z.im * ‖v‖ ^ 2 := by
      rw [inner_sub_right, inner_smul_right, e, Complex.sub_im, (hA v).1, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    have h2 : |(inner ℂ v (A v - z • v)).im| ≤ ‖v‖ * ‖A v - z • v‖ :=
      (Complex.abs_im_le_norm _).trans (norm_inner_le_norm _ _)
    rw [h1, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg ‖v‖)] at h2
    by_cases hv : ‖v‖ = 0
    · rw [hv, mul_zero]; exact norm_nonneg _
    · have hvp : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv)
      have h3 : ‖v‖ * (|z.im| * ‖v‖) ≤ ‖v‖ * ‖A v - z • v‖ := by
        rw [show ‖v‖ * (|z.im| * ‖v‖) = |z.im| * ‖v‖ ^ 2 by ring]
        exact h2
      exact le_of_mul_le_mul_left h3 hvp
  refine ⟨key, fun v => ?_, fun v w hvw => ?_⟩
  · have hW : 0 ≤ ‖A v - z • v‖ := norm_nonneg _
    have hv : ‖v‖ ≤ ‖A v - z • v‖ / |z.im| := by
      rw [le_div_iff₀ him]
      linarith [key v]
    have h3 : (inner ℂ v (A v)).re = (inner ℂ v (A v - z • v)).re + z.re * ‖v‖ ^ 2 := by
      rw [inner_sub_right, inner_smul_right, e, Complex.sub_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    have h4 : (inner ℂ v (A v - z • v)).re ≤ ‖v‖ * ‖A v - z • v‖ :=
      (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
    have h5 : z.re * ‖v‖ ^ 2 ≤ |z.re| * ‖v‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
    have h6 : ‖v‖ * ‖A v - z • v‖ ≤ ‖A v - z • v‖ / |z.im| * ‖A v - z • v‖ :=
      mul_le_mul_of_nonneg_right hv hW
    have h7 : ‖v‖ ^ 2 ≤ (‖A v - z • v‖ / |z.im|) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hv 2
    have h8 : |z.re| * ‖v‖ ^ 2 ≤ |z.re| * (‖A v - z • v‖ / |z.im|) ^ 2 :=
      mul_le_mul_of_nonneg_left h7 (abs_nonneg _)
    have h9 : (1 / |z.im| + |z.re| / |z.im| ^ 2) * ‖A v - z • v‖ ^ 2 =
        ‖A v - z • v‖ / |z.im| * ‖A v - z • v‖ + |z.re| * (‖A v - z • v‖ / |z.im|) ^ 2 := by
      field_simp
    rw [h9, h3]
    linarith
  · have h1 : A (v - w) - z • (v - w) = 0 := by
      have h2 : A v - z • v = A w - z • w := hvw
      rw [map_sub, smul_sub]
      rw [sub_sub_sub_comm, h2, sub_self]
    have h3 := key (v - w)
    rw [h1, norm_zero] at h3
    have h4 : ‖v - w‖ ≤ 0 := by
      by_contra hc
      push_neg at hc
      nlinarith
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h4)
