import OMAStatements.S_mo_403457
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_403457.main := by
  have key : ∀ A : Matrix.specialOrthogonalGroup (Fin 2) ℝ,
      A.1 1 1 = A.1 0 0 ∧ A.1 1 0 = -A.1 0 1 := by
    intro A
    have h := Matrix.mem_specialOrthogonalGroup_iff.1 A.2
    have h1 := (Matrix.mem_orthogonalGroup_iff (Fin 2) ℝ).1 h.1
    have hdet := h.2
    rw [Matrix.det_fin_two] at hdet
    have e00 := congrFun (congrFun h1 0) 0
    have e11 := congrFun (congrFun h1 1) 1
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply] at e00 e11
    have hs : (A.1 1 1 - A.1 0 0) ^ 2 + (A.1 1 0 + A.1 0 1) ^ 2 = 0 := by
      linear_combination e00 + e11 - 2 * hdet
    have h2 : (A.1 1 1 - A.1 0 0) ^ 2 = 0 := by
      nlinarith [sq_nonneg (A.1 1 1 - A.1 0 0), sq_nonneg (A.1 1 0 + A.1 0 1)]
    have h3 : (A.1 1 0 + A.1 0 1) ^ 2 = 0 := by
      nlinarith [sq_nonneg (A.1 1 1 - A.1 0 0), sq_nonneg (A.1 1 0 + A.1 0 1)]
    exact ⟨sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h2),
      eq_neg_of_add_eq_zero_left ((pow_eq_zero_iff two_ne_zero).1 h3)⟩
  constructor
  · intro A B
    obtain ⟨a1, a2⟩ := key A
    obtain ⟨b1, b2⟩ := key B
    apply Subtype.ext
    show A.1 * B.1 = B.1 * A.1
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, a1, a2, b1, b2] <;>
      ring
  · have hA : (!![0, -1, 0; 1, 0, 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℝ) ∈
        Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
      rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
      constructor
      · ext i j
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.star_eq_conjTranspose]
      · simp [Matrix.det_fin_three]
    have hB : (!![1, 0, 0; 0, 0, -1; 0, 1, 0] : Matrix (Fin 3) (Fin 3) ℝ) ∈
        Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
      rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
      constructor
      · ext i j
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.star_eq_conjTranspose]
      · simp [Matrix.det_fin_three]
    refine ⟨⟨_, hA⟩, ⟨_, hB⟩, fun h => ?_⟩
    have h' := congrArg (fun M : Matrix.specialOrthogonalGroup (Fin 3) ℝ => M.1 0 2) h
    simp [Matrix.mul_apply, Fin.sum_univ_three] at h'
