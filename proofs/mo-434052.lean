import OMAStatements.S_mo_434052
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_434052.main := by
  intro G X _ _ _ _ g
  rw [LinearMap.trace_eq_matrix_trace ℚ (Pi.basisFun ℚ X)]
  simp [Matrix.trace, LinearMap.toMatrix_apply, Pi.single_apply, Finset.sum_ite, Finset.filter_filter]
