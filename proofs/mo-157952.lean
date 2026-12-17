-- Upstream: statements/mo-157952.lean (declaration OMA.S_mo_157952.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_157952
import Mathlib

open OMA.S_mo_157952 MeasureTheory MeasureTheory.Measure

theorem OMA.solution : type_of% @OMA.S_mo_157952.main := by
  intro G _ _ _ _ _ _ K₀
  refine ⟨inferInstance, haarMeasure_self, fun mu _ _ => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have := haarMeasure_unique mu K₀
    rw [h, one_smul] at this
    exact this.symm
  · rw [← h]
    exact haarMeasure_self
