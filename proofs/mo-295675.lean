import OMAStatements.S_mo_295675
import Mathlib

open scoped ComplexOrder

theorem OMA.solution : type_of% @OMA.S_mo_295675.main := by
  intro m n _ _ _ _ A B X Y
  have hps : 0 ≤ Matrix.trace (X.conjTranspose * X) :=
    (Matrix.posSemidef_conjTranspose_mul_self X).trace_nonneg
  have h1 := Complex.nonneg_iff.1 hps
  exact ⟨Matrix.trace_kronecker A B, Matrix.conjTranspose_kronecker A B, Matrix.trace_mul_comm X Y,
    h1.1, h1.2.symm, Matrix.trace_conjTranspose_mul_self_eq_zero_iff⟩
