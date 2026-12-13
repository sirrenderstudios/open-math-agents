import OMAStatements.S_mo_373803
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_373803.main := by
  refine ⟨fun V _ _ _ _ T => Module.End.exists_eigenvalue T,
    Matrix.toLin' !![0, -1; 1, 0], fun μ hμ => ?_⟩
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have h := Module.End.mem_eigenspace_iff.1 hv.1
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
  apply hv.2
  have hmul : v 0 * (1 + μ ^ 2) = 0 := by linear_combination h1 - μ * h0
  have hv0 : v 0 = 0 := (mul_eq_zero.1 hmul).resolve_right (by positivity)
  have hv1 : v 1 = 0 := by
    rw [hv0] at h0; linarith
  funext i
  fin_cases i
  · exact hv0
  · exact hv1
