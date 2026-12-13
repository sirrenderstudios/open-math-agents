import OMAStatements.S_mo_438707
import Mathlib

open scoped ComplexOrder

theorem OMA.solution : type_of% @OMA.S_mo_438707.main := by
  intro N A B C c
  refine ⟨by rw [Matrix.trace_mul_comm], by rw [add_mul, Matrix.trace_add, Complex.add_re], ?_,
    fun hA => ?_, fun hA hB => hA.add hB, fun hA hc => ?_⟩
  · rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  · have hps : (A.conjTranspose * A).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self A
    rw [hA.eq] at hps
    have h0 : 0 ≤ (A * A).trace := hps.trace_nonneg
    have h1 := Complex.nonneg_iff.1 h0
    refine ⟨h1.1, ⟨fun hz => ?_, fun hA0 => by rw [hA0]; simp⟩⟩
    have ht : (A * A).trace = 0 := Complex.ext hz h1.2.symm
    have h2 : (A.conjTranspose * A).trace = 0 := by rw [hA.eq]; exact ht
    exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff.1 h2
  · exact hA.smul (Complex.zero_le_real.2 hc)
