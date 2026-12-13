import OMAStatements.S_mo_307791
import Mathlib

open Polynomial in
lemma OMA.td3 (r : Polynomial ℂ) (hr : r ≠ 0) :
    (r ^ 3).natTrailingDegree = 3 * r.natTrailingDegree := by
  have h2 : r * r ≠ 0 := mul_ne_zero hr hr
  rw [pow_succ, pow_succ, pow_one, Polynomial.natTrailingDegree_mul h2 hr,
    Polynomial.natTrailingDegree_mul hr hr]
  ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_307791.main) := by
  rintro ⟨p, q, hq, h⟩
  have h3 : (Polynomial.X + 3 : Polynomial ℂ) ≠ 0 := by
    intro e
    have := congrArg (Polynomial.eval 0) e
    simp at this
  have h27 : (Polynomial.X + 27 : Polynomial ℂ) ≠ 0 := by
    intro e
    have := congrArg (Polynomial.eval 0) e
    simp at this
  have hl : (Polynomial.X + 3 : Polynomial ℂ) ^ 3 * (Polynomial.X + 27) * q ^ 3 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 3 h3) h27) (pow_ne_zero 3 hq)
  have hp : p ≠ 0 := by
    rintro rfl
    apply hl
    rw [h]; simp
  have t3 : (Polynomial.X + 3 : Polynomial ℂ).natTrailingDegree = 0 := by
    apply Polynomial.natTrailingDegree_eq_zero_of_constantCoeff_ne_zero
    simp
  have t27 : (Polynomial.X + 27 : Polynomial ℂ).natTrailingDegree = 0 := by
    apply Polynomial.natTrailingDegree_eq_zero_of_constantCoeff_ne_zero
    simp
  have hm := congrArg Polynomial.natTrailingDegree h
  rw [Polynomial.natTrailingDegree_mul (mul_ne_zero (pow_ne_zero 3 h3) h27) (pow_ne_zero 3 hq),
    Polynomial.natTrailingDegree_mul (pow_ne_zero 3 h3) h27, OMA.td3 _ h3, OMA.td3 _ hq, t3, t27,
    Polynomial.natTrailingDegree_mul Polynomial.X_ne_zero (pow_ne_zero 3 hp), OMA.td3 _ hp,
    Polynomial.natTrailingDegree_X] at hm
  omega
