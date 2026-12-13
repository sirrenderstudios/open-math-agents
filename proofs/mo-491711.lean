-- Upstream: statements/mo-491711.lean (declaration OMA.S_mo_491711.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_491711
import Mathlib

open OMA.S_mo_491711

theorem OMA.solution : type_of% @OMA.S_mo_491711.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X U
    exact ⟨id, Ultrafilter.map_id U⟩
  · rintro X Y Z U V W ⟨f, hf⟩ ⟨g, hg⟩
    exact ⟨f ∘ g, by rw [← Ultrafilter.map_map, hg, hf]⟩
  · intro X Y x V
    refine ⟨fun _ => x, ?_⟩
    apply Ultrafilter.coe_injective
    simp only [Ultrafilter.coe_map, Ultrafilter.coe_pure]
    exact Filter.map_const
  · rintro X Y U y ⟨f, hf⟩
    exact ⟨f y, by rw [← hf, Ultrafilter.map_pure]⟩
