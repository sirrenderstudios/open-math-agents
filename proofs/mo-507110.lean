-- Upstream: statements/mo-507110.lean (declaration OMA.S_mo_507110.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_507110
import Mathlib

open OMA.S_mo_507110

theorem OMA.solution : type_of% @OMA.S_mo_507110.main := by
  refine ⟨fun M hM => ?_, ?_⟩
  · have hint : ∀ R : ℝ, 0 ≤ R → ∫ s in (0 : ℝ)..R, (1 / (s + M) ^ 2 - 2 * s / (s + M) ^ 3) = R / (R + M) ^ 2 := by
      intro R hR
      have h : ∫ s in (0 : ℝ)..R, (1 / (s + M) ^ 2 - 2 * s / (s + M) ^ 3) = R / (R + M) ^ 2 - 0 / (0 + M) ^ 2 := by
        apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => s / (s + M) ^ 2)
        · intro x hx
          rw [Set.uIcc_of_le hR] at hx
          have hne : x + M ≠ 0 := by have := hx.1; positivity
          have h2 : HasDerivAt (fun y : ℝ => (y + M) ^ 2) (2 * (x + M)) x := by
            have h := (hasDerivAt_pow 2 (x + M)).comp x ((hasDerivAt_id' x).add_const M)
            simpa [Function.comp_def] using h
          have hd := (hasDerivAt_id' x).div h2 (pow_ne_zero 2 hne)
          refine HasDerivAt.congr_deriv hd ?_
          field_simp
        · apply ContinuousOn.intervalIntegrable
          intro x hx
          rw [Set.uIcc_of_le hR] at hx
          have hne : x + M ≠ 0 := by have := hx.1; positivity
          apply ContinuousAt.continuousWithinAt
          apply ContinuousAt.sub
          · exact continuousAt_const.div (by fun_prop) (pow_ne_zero 2 hne)
          · exact (continuousAt_const.mul continuousAt_id).div (by fun_prop) (pow_ne_zero 3 hne)
      rw [h]; simp
    refine ⟨hint, ?_⟩
    have hz : Filter.Tendsto (fun R : ℝ => R / (R + M) ^ 2) Filter.atTop (nhds 0) := by
      have hb : Filter.Tendsto (fun R : ℝ => 1 / (R + M)) Filter.atTop (nhds 0) := by
        have := tendsto_inv_atTop_zero.comp (Filter.tendsto_atTop_add_const_right Filter.atTop M Filter.tendsto_id)
        simpa only [one_div, Function.comp_def, id] using this
      apply squeeze_zero' (g := fun R : ℝ => 1 / (R + M))
      · filter_upwards [Filter.eventually_ge_atTop 0] with R hR
        positivity
      · filter_upwards [Filter.eventually_ge_atTop 0] with R hR
        have hp : 0 < R + M := by positivity
        rw [div_le_div_iff₀ (by positivity) hp]
        nlinarith [sq_nonneg (R + M)]
      · exact hb
    refine hz.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 0] with R hR
    exact (hint R hR).symm
  · intro X b c hX h1 h2
    have hne : (X + c) ^ 2 - b ^ 2 ≠ 0 := by
      have : (X + c) ^ 2 - b ^ 2 = (X + b + c) * (X - b + c) := by ring
      rw [this]; exact mul_ne_zero h1 h2
    have hne2 : X + c ≠ 0 ∨ True := Or.inr trivial
    field_simp
    ring
