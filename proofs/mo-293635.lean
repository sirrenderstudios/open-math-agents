import OMAStatements.S_mo_293635
import Mathlib

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_293635.main := by
  intro Ω _ μ _ f hf hint
  have hf2 : MemLp f 2 μ := (memLp_two_iff_integrable_sq hf).2 hint
  have hg : MemLp (fun x => |f x|) (ENNReal.ofReal 2) μ := by
    have : MemLp (fun x => ‖f x‖) 2 μ := hf2.norm
    simpa using this
  have h1 : MemLp (fun _ : Ω => (1 : ℝ)) (ENNReal.ofReal 2) μ := memLp_const 1
  have key := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall fun _ => zero_le_one)
    (Filter.Eventually.of_forall fun x => abs_nonneg (f x)) h1 hg
  simp only [Pi.one_apply, one_mul, Real.one_rpow, integral_const, smul_eq_mul, mul_one] at key
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  have e : ∫ x, (f x) ^ 2 ∂μ = ∫ x, |f x| ^ (2 : ℝ) ∂μ := by
    congr 1; funext x; rw [Real.rpow_two, sq_abs]
  rw [e]
  exact key
