-- Upstream: statements/mo-226482.lean (declaration OMA.S_mo_226482.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_226482
import Mathlib

open OMA.S_mo_226482

theorem OMA.solution : type_of% @OMA.S_mo_226482.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro α F _
    exact Ultrafilter.exists_le F
  · intro α U
    constructor
    · constructor
      · rintro ⟨a, rfl⟩
        exact ⟨a, Ultrafilter.mem_pure.mpr rfl⟩
      · rintro ⟨a, h⟩
        obtain ⟨x, _, hx⟩ := Ultrafilter.eq_pure_of_finite_mem (Set.finite_singleton a) h
        exact ⟨x, hx⟩
    · constructor
      · rintro ⟨a, rfl⟩
        exact ⟨{a}, Set.finite_singleton a, Ultrafilter.mem_pure.mpr rfl⟩
      · rintro ⟨s, hs, h⟩
        obtain ⟨x, _, hx⟩ := Ultrafilter.eq_pure_of_finite_mem hs h
        exact ⟨x, hx⟩
  · intro α _
    refine ⟨Filter.hyperfilter α, Filter.hyperfilter_le_cofinite, fun a h => ?_⟩
    have hm : ({a} : Set α) ∈ Filter.hyperfilter α := by
      rw [h]
      exact Ultrafilter.mem_pure.mpr rfl
    first
      | exact Filter.notMem_hyperfilter_of_finite (Set.finite_singleton a) hm
      | exact Filter.nmem_hyperfilter_of_finite (Set.finite_singleton a) hm
      | exact (Set.finite_singleton a).notMem_hyperfilter hm
      | exact (Set.finite_singleton a).nmem_hyperfilter hm
