import OMAStatements.S_mo_243087
import Mathlib

open Matrix ComplexOrder OMA.S_mo_243087

theorem OMA.solution : type_of% @OMA.S_mo_243087.main := by
  intro n
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A A' C r
    constructor
    · simp only [B, Matrix.add_mul, trace_add, neg_add, Complex.add_re]
    · simp only [B, Matrix.smul_mul, trace_smul, smul_eq_mul, ← mul_neg, Complex.re_ofReal_mul]
  · intro A C
    simp only [B, trace_mul_comm A C]
  · intro A hA
    have h1 : -(A * A).trace = (Aᴴ * A).trace := by rw [hA.1, Matrix.neg_mul, trace_neg]
    have h0 : 0 ≤ (Aᴴ * A).trace := (posSemidef_conjTranspose_mul_self A).trace_nonneg
    rw [Complex.le_def] at h0
    simp only [B, h1]
    refine ⟨by simpa using h0.1, ?_⟩
    constructor
    · intro h
      rw [← trace_conjTranspose_mul_self_eq_zero_iff]
      apply Complex.ext
      · simpa using h
      · simpa using h0.2.symm
    · rintro rfl
      simp
  · intro U hU A C
    have hU' : Uᴴ * U = 1 := by
      have := (mem_unitaryGroup_iff').1 hU
      simpa [Matrix.star_eq_conjTranspose] using this
    have e : (U * A * Uᴴ) * (U * C * Uᴴ) = U * (A * C) * Uᴴ := by
      calc (U * A * Uᴴ) * (U * C * Uᴴ) = U * A * (Uᴴ * U) * C * Uᴴ := by simp only [mul_assoc]
        _ = U * (A * C) * Uᴴ := by rw [hU', Matrix.mul_one]; simp only [mul_assoc]
    simp only [B]
    rw [e, trace_mul_comm, ← mul_assoc, hU', Matrix.one_mul]
