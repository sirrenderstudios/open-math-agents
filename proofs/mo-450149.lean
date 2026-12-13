-- Upstream: statements/mo-450149.lean (declaration OMA.S_mo_450149.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_450149
import Mathlib

open OMA.S_mo_450149

theorem OMA.solution : type_of% @OMA.S_mo_450149.main := by
  intro a ha f
  have hne : |a| ≠ 0 := abs_ne_zero.mpr ha
  calc ∫ x : ℝ, f (a * x) * |x|⁻¹ = ∫ x : ℝ, |a| * (f (a * x) * |a * x|⁻¹) := by
        congr 1
        funext x
        rw [abs_mul, mul_inv, mul_left_comm, ← mul_assoc |a|, mul_inv_cancel₀ hne, one_mul]
    _ = |a| * ∫ x : ℝ, f (a * x) * |a * x|⁻¹ := MeasureTheory.integral_const_mul _ _
    _ = |a| * (|a⁻¹| • ∫ y : ℝ, f y * |y|⁻¹) := by
        rw [← MeasureTheory.Measure.integral_comp_mul_left (fun y : ℝ => f y * |y|⁻¹) a]
    _ = ∫ x : ℝ, f x * |x|⁻¹ := by
        rw [smul_eq_mul, ← mul_assoc, abs_inv, mul_inv_cancel₀ hne, one_mul]
