-- Upstream: statements/mo-448933.lean (declaration OMA.S_mo_448933.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_448933
import Mathlib

open OMA.S_mo_448933

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_448933.main := by
  intro Z A D _ _ μ _ T hT m t u w L hL hc0 hctop ν
  have hLT : Measurable (L ∘ T) := hL.comp hT
  have hmap : ν.map T = posterior (μ.map T) L := by
    show (((∫⁻ z, (L ∘ T) z ∂μ)⁻¹ • μ.withDensity (L ∘ T)).map T) =
      (∫⁻ a, L a ∂(μ.map T))⁻¹ • (μ.map T).withDensity L
    rw [lintegral_map hL hT, Measure.map_smul]
    congr 1
    ext s hs
    rw [Measure.map_apply hT hs, withDensity_apply _ (hT hs), withDensity_apply _ hs,
      setLIntegral_map hs hL hT]
    rfl
  refine ⟨?_, hmap, ?_, ?_⟩
  · show ((∫⁻ z, (L ∘ T) z ∂μ)⁻¹ • μ.withDensity (L ∘ T)) Set.univ = 1
    rw [Measure.smul_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      smul_eq_mul]
    exact ENNReal.inv_mul_cancel hc0 hctop
  · intro Y _ F hF
    rw [← Measure.map_map hF hT, hmap]
  · intro v hv
    have e : (w ∘ observe v t ∘ T) = L ∘ T := by
      funext z
      simp only [Function.comp_apply, L]
      congr 1
      funext j
      exact hv z j
    rw [e]
