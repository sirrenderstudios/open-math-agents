-- Upstream: statements/mo-441587.lean (declaration OMA.S_mo_441587.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_441587
import Mathlib

open MeasureTheory
open scoped FourierTransform

theorem OMA.solution : type_of% @OMA.S_mo_441587.main := by
  intro f g hf hg ξ
  have key : ∀ (h : ℝ → ℂ) (w : ℝ), OMA.S_mo_441587.fourier h w = 𝓕 h (-w) := by
    intro h w
    rw [Real.fourier_real_eq_integral_exp_smul]
    unfold OMA.S_mo_441587.fourier
    congr 1
    ext x
    rw [smul_eq_mul]
    congr 2
    push_cast
    ring
  have hc : OMA.S_mo_441587.conv f g = convolution f g (ContinuousLinearMap.mul ℂ ℂ) volume := by
    ext x
    rw [convolution_def]
    rfl
  rw [key, key, key, hc]
  exact Real.fourier_mul_convolution_eq hf hg (-ξ)
