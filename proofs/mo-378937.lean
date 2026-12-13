import OMAStatements.S_mo_378937
import Mathlib

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_378937.main := by
  intro α _ μ Q₀ Q₁ h1 h2 h3 f hf0 hf1
  have hQ0 : 0 < Q₀ := by linarith
  have hQ1 : 0 < Q₁ := by linarith
  have i0 := hf0.integrable_norm_rpow (ENNReal.ofReal_pos.2 hQ0).ne' ENNReal.ofReal_ne_top
  have i1 := hf1.integrable_norm_rpow (ENNReal.ofReal_pos.2 hQ1).ne' ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hQ0.le] at i0
  rw [ENNReal.toReal_ofReal hQ1.le] at i1
  rw [memLp_two_iff_integrable_sq hf0.1]
  refine (i0.add i1).mono' (hf0.1.pow 2) (Filter.Eventually.of_forall fun x => ?_)
  show ‖f x ^ 2‖ ≤ ‖f x‖ ^ Q₀ + ‖f x‖ ^ Q₁
  rw [norm_pow]
  have ht : 0 ≤ ‖f x‖ := norm_nonneg _
  have e : ‖f x‖ ^ 2 = ‖f x‖ ^ (2 : ℝ) := (Real.rpow_two _).symm
  rw [e]
  rcases le_total ‖f x‖ 1 with h | h
  · have h4 := Real.rpow_le_rpow_of_exponent_ge' ht h hQ0.le h2.le
    linarith [Real.rpow_nonneg ht Q₁]
  · have h4 := Real.rpow_le_rpow_of_exponent_le h h3.le
    linarith [Real.rpow_nonneg ht Q₀]
