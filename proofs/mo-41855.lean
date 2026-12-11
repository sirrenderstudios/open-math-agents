-- Upstream: statements/mo-41855.lean (declaration OMA.S_mo_41855.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_41855
import Mathlib

open Filter MeasureTheory
open scoped BigOperators ENNReal NNReal Topology
open OMA.S_mo_41855

theorem OMA.solution : type_of% @OMA.S_mo_41855.main := by
  intro α Ω _ _ μ P _ V p hp hp0 f hf X ν g
  have hgi : Integrable g ν := by
    show Integrable g ((μ.restrict V).withDensity (fun x => (p x : ENNReal)))
    rw [integrable_withDensity_iff_integrable_smul hp]
    refine (hf : Integrable f (μ.restrict V)).congr ?_
    filter_upwards [hp0] with x hx
    have hx' : (p x : ℝ) ≠ 0 := by exact_mod_cast hx
    simp only [g, NNReal.smul_def, smul_eq_mul]
    field_simp
  have hgint : ∫ x, g x ∂ν = ∫ x in V, f x ∂μ := by
    show ∫ x, g x ∂((μ.restrict V).withDensity (fun x => (p x : ENNReal))) = _
    rw [integral_withDensity_eq_integral_smul hp]
    refine integral_congr_ae ?_
    filter_upwards [hp0] with x hx
    have hx' : (p x : ℝ) ≠ 0 := by exact_mod_cast hx
    simp only [g, NNReal.smul_def, smul_eq_mul]
    field_simp
  refine ⟨fun hX n hn => ?_, fun h => ?_⟩
  · have hint : ∀ i, Integrable (fun ω => g (X i ω)) P := fun i =>
      (by rw [(hX i).map_eq]; exact hgi : Integrable g (P.map (X i))).comp_measurable
        (hX i).measurable
    have hi : ∀ i, ∫ ω, g (X i ω) ∂P = ∫ x in V, f x ∂μ := by
      intro i
      have e := integral_map (μ := P) (hX i).measurable.aemeasurable
        (by rw [(hX i).map_eq]; exact hgi.aestronglyMeasurable : AEStronglyMeasurable g (P.map (X i)))
      rw [(hX i).map_eq] at e
      rw [← e, hgint]
    unfold sampleMean
    rw [integral_div, integral_finsetSum _ (fun i _ => hint i)]
    simp only [hi, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
  · have := h g hgi
    simpa only [hgint] using this
