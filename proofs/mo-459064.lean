import OMAStatements.S_mo_459064
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_459064.main) := by
  intro h
  have h2 : (2 : ℂ) ≠ 0 := by norm_num
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have hs : (2 : ℂ) + Complex.I ≠ 0 := by
    intro e
    have := congrArg Complex.im e
    simp at this
  have n2 : ‖(2 : ℂ)‖ ≠ 0 := norm_ne_zero_iff.2 h2
  have nI : ‖Complex.I‖ ≠ 0 := norm_ne_zero_iff.2 hI
  have e1 : ‖(2 : ℂ)‖ * Real.sin (Complex.arg 2) = 0 := by
    rw [Complex.sin_arg, mul_div_cancel₀ _ n2]; simp
  have e2 : ‖Complex.I‖ * Real.sin (Complex.arg Complex.I) = 1 := by
    rw [Complex.sin_arg, mul_div_cancel₀ _ nI]; simp
  have e3 : ‖(2 : ℂ)‖ * Real.cos (Complex.arg 2) = 2 := by
    rw [Complex.cos_arg h2, mul_div_cancel₀ _ n2]; simp
  have e4 : ‖Complex.I‖ * Real.cos (Complex.arg Complex.I) = 0 := by
    rw [Complex.cos_arg hI, mul_div_cancel₀ _ nI]; simp
  have key := h 2 Complex.I h2 hI hs (by rw [e1, e2]; norm_num)
  rw [e1, e2, e3, e4, Complex.tan_arg] at key
  simp at key
  norm_num at key
