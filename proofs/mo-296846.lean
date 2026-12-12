-- Upstream: statements/mo-296846.lean (declaration OMA.S_mo_296846.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_296846
import Mathlib

open OMA.S_mo_296846

theorem OMA.solution : type_of% @OMA.S_mo_296846.main := by
  intro g B hB hg hsupp k
  have hb : ∀ ξ : ℝ, ‖(Complex.I * (ξ : ℂ)) ^ k * g ξ‖ ≤ B ^ k * ‖g ξ‖ := by
    intro ξ
    by_cases h : B < |ξ|
    · simp [hsupp ξ h]
    · rw [norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (not_lt.1 h) k)
        (norm_nonneg _)
  have hi : MeasureTheory.Integrable (fun ξ : ℝ => (Complex.I * (ξ : ℂ)) ^ k * g ξ) :=
    MeasureTheory.Integrable.mono' (hg.norm.const_mul (B ^ k))
      ((by fun_prop : Continuous fun ξ : ℝ => (Complex.I * (ξ : ℂ)) ^ k).aestronglyMeasurable.mul
        hg.1) (MeasureTheory.ae_of_all _ hb)
  refine ⟨hi, ?_⟩
  rw [← MeasureTheory.integral_const_mul]
  exact MeasureTheory.integral_mono hi.norm (hg.norm.const_mul _) hb
