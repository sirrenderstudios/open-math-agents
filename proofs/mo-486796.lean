import OMAStatements.S_mo_486796
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_486796.main := by
  intro n P A H hPP hPh h1 h2
  have hPA : P * A = A := by
    have h := h1
    rw [sub_mul, one_mul, sub_eq_zero] at h
    exact h.symm
  have hAhP : A.conjTranspose * P = A.conjTranspose := by
    have h := congrArg Matrix.conjTranspose hPA
    rw [Matrix.conjTranspose_mul, hPh] at h
    exact h
  have h3 : P * (A * A.conjTranspose) * P = A * A.conjTranspose := by
    rw [← mul_assoc, hPA, mul_assoc, hAhP]
  have htr : Matrix.trace (P * H * P) = Matrix.trace (P * H) := by
    rw [Matrix.trace_mul_comm, ← mul_assoc, hPP]
  have hAA : Matrix.trace (A * A.conjTranspose) =
      ∑ i : Fin n, ∑ j : Fin n, ((‖A i j‖ ^ 2 : ℝ) : ℂ) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h4 : Matrix.trace (P * H * P - A * A.conjTranspose) =
      Matrix.trace (P * H) - ∑ i : Fin n, ∑ j : Fin n, ((‖A i j‖ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.trace_sub, htr, hAA]
  have h5 : (Matrix.trace (P * H * P - A * A.conjTranspose)).re =
      (Matrix.trace (P * H)).re - ∑ i : Fin n, ∑ j : Fin n, ‖A i j‖ ^ 2 := by
    rw [h4, Complex.sub_re]
    congr 1
    simp only [Complex.re_sum, Complex.ofReal_re]
  refine ⟨hPA, h3, h4, h5, ?_⟩
  rw [h5]
  have hnn : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, ‖A i j‖ ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg ‖A i j‖
  linarith
