import OMAStatements.S_mo_484813
import Mathlib

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_484813.main := by
  intro X Y _ _ μ _ T S π hS hπ h
  have hmp : MeasurePreserving π μ (μ.map π) := hπ.measurePreserving μ
  have hsemi : Function.Semiconj π T S := fun x => congrFun h x
  refine ⟨fun hT => ⟨Measure.isProbabilityMeasure_map hπ.aemeasurable, hS, ?_⟩,
    fun hT => hmp.ergodic_of_ergodic_semiconj hT hS hsemi⟩
  rw [Measure.map_map hS hπ, ← h, ← Measure.map_map hπ hT.measurable, hT.map_eq]
