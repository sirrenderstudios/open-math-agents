import OMAStatements.S_mo_452599
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_452599.main := by
  intro n U V
  refine ⟨?_, ?_, ?_⟩
  · show Matrix.trace ((V : Matrix (Fin n) (Fin n) ℂ) * (U : Matrix (Fin n) (Fin n) ℂ) *
      ((V⁻¹ : Matrix.unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)) = _
    rw [Matrix.trace_mul_comm, ← mul_assoc]
    have h : ((V⁻¹ : Matrix.unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *
        (V : Matrix (Fin n) (Fin n) ℂ) = 1 := congrArg Subtype.val (inv_mul_cancel V)
    rw [h, one_mul]
  · show Matrix.trace (Matrix.conjTranspose (U : Matrix (Fin n) (Fin n) ℂ)) = _
    exact Matrix.trace_conjTranspose _
  · calc ‖Matrix.trace (U : Matrix (Fin n) (Fin n) ℂ)‖
        ≤ ∑ i : Fin n, ‖(U : Matrix (Fin n) (Fin n) ℂ) i i‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin n, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ => entry_norm_bound_of_unitary U.2 i i
      _ = (n : ℝ) := by simp
