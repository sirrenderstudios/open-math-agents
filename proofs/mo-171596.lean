-- Upstream: statements/mo-171596.lean (declaration OMA.S_mo_171596.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_171596
import Mathlib

open OMA.S_mo_171596

theorem OMA.solution : type_of% @OMA.S_mo_171596.main := by
  intro x y
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_pair] at h
    obtain ⟨a, b, h⟩ := h
    have := congrArg (fun p => Polynomial.coeff p 1) h
    simp [← mul_assoc, Polynomial.coeff_mul_X_pow', Polynomial.coeff_mul_X, Polynomial.coeff_X] at this
    omega
  · rw [← sub_eq_zero]
    have : (1 + x) ^ 4 - 1 = Ideal.Quotient.mk _ ((1 + Polynomial.X) ^ 4 - 1) := by simp [x]
    rw [this, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_pair]
    exact ⟨2 + 3 * Polynomial.X + 2 * Polynomial.X ^ 2, 1, by ring⟩
  · rw [← sub_eq_zero]
    have : y ^ 2 - -2 * y = Ideal.Quotient.mk _ (Polynomial.X ^ 2 + 2 * Polynomial.X) := by
      rw [map_add, map_mul, map_pow, map_ofNat]; ring
    rw [this, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_pair]
    exact ⟨1, 0, by ring⟩
  · have : y ^ 4 = Ideal.Quotient.mk _ (Polynomial.X ^ 4) := by simp [y]
    rw [this, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_pair]
    exact ⟨0, 1, by ring⟩
  · have : 8 * y = Ideal.Quotient.mk _ (8 * Polynomial.X) := by rw [map_mul, map_ofNat]
    rw [this, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_pair]
    exact ⟨Polynomial.X ^ 2 - 2 * Polynomial.X + 4, -1, by ring⟩
  · have : 4 * y = Ideal.Quotient.mk _ (4 * Polynomial.X) := by rw [map_mul, map_ofNat]
    rw [this, Ne, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_pair]
    rintro ⟨a, b, h⟩
    have h1 := congrArg (fun p => Polynomial.coeff p 1) h
    have h2 := congrArg (fun p => Polynomial.coeff p 2) h
    have h3 := congrArg (fun p => Polynomial.coeff p 3) h
    simp [mul_add, ← mul_assoc, Polynomial.coeff_mul_X_pow',
      Polynomial.coeff_mul_X, Polynomial.coeff_X] at h1 h2 h3
    omega
