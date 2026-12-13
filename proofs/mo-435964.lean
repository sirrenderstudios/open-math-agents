-- Upstream: statements/mo-435964.lean (declaration OMA.S_mo_435964.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_435964
import Mathlib

open Filter MeasureTheory Set
open OMA.S_mo_435964

theorem OMA.solution : type_of% @OMA.S_mo_435964.main := by
  have hI : ∀ ξ x r : ℝ, 0 < x ^ 2 + r ^ 2 →
      timeIntegral ξ x r = Real.exp (ξ * x) / (x ^ 2 + r ^ 2) := by
    intro ξ x r ha
    have hc : -(x ^ 2 + r ^ 2) / 4 < 0 := by linarith
    have key := integral_comp_rpow_Ioi
      (fun y => Real.exp (ξ * x) * Real.exp (-(x ^ 2 + r ^ 2) / 4 * y) / 4) (p := -1)
      (by norm_num)
    have rhs : ∫ y in Ioi 0, Real.exp (ξ * x) * Real.exp (-(x ^ 2 + r ^ 2) / 4 * y) / 4
        = Real.exp (ξ * x) / (x ^ 2 + r ^ 2) := by
      rw [integral_div, integral_const_mul, integral_exp_mul_Ioi hc]
      simp only [mul_zero, Real.exp_zero]
      field_simp
    unfold timeIntegral
    rw [← rhs, ← key]
    refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    have ht' : (0 : ℝ) < t := ht
    simp only [heatKernel, smul_eq_mul]
    rw [show (-1 : ℝ) - 1 = -2 by norm_num, Real.rpow_neg ht'.le, Real.rpow_neg_one,
      Real.rpow_two, show -(x ^ 2 + r ^ 2) / 4 * t⁻¹ = -(x ^ 2 + r ^ 2) / (4 * t) by
        field_simp]
    field_simp
    norm_num
  have hL : ∀ b r : ℝ, 0 < b →
      Tendsto (fun y => Real.exp (b * y) / (y ^ 2 + r ^ 2)) atTop atTop := by
    intro b r hb
    have h0 := (tendsto_exp_mul_div_rpow_atTop 2 b hb).atTop_div_const (by norm_num : (0:ℝ) < 2)
    refine tendsto_atTop_mono' atTop ?_ h0
    filter_upwards [eventually_ge_atTop (|r| + 1)] with y hy
    have hy0 : 0 < y := by linarith [abs_nonneg r]
    have hr : r ^ 2 ≤ y ^ 2 := by
      rw [← sq_abs r]
      exact pow_le_pow_left₀ (abs_nonneg r) (by linarith) 2
    rw [Real.rpow_two, div_div]
    apply div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity)
    linarith
  refine ⟨hI, ?_, ?_⟩
  · intro ξ r hξ
    refine (hL ξ r hξ).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [hI ξ x r (by positivity)]
  · intro ξ r hξ
    have h1 := (hL (-ξ) r (by linarith)).comp tendsto_neg_atBot_atTop
    refine h1.congr' ?_
    filter_upwards [eventually_lt_atBot 0] with x hx
    have hx2 : 0 < x ^ 2 + r ^ 2 := by nlinarith [sq_nonneg r]
    simp only [Function.comp, hI ξ x r hx2]
    ring_nf
