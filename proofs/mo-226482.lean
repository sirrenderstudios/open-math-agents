-- Upstream: statements/mo-226482.lean (declaration OMA.S_mo_226482.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_226482
import Mathlib

open OMA.S_mo_226482

theorem OMA.solution : type_of% @OMA.S_mo_226482.main := by
  refine ⟨fun α F _ => Ultrafilter.exists_le F, fun α U => ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩
  · rintro ⟨a, rfl⟩; exact ⟨a, by simp⟩
  · rintro ⟨a, h⟩
    exact ⟨a, Ultrafilter.eq_of_le (by rw [Ultrafilter.coe_pure, Filter.le_pure_iff]; exact h)⟩
  · rintro ⟨a, rfl⟩; exact ⟨{a}, Set.finite_singleton a, by simp⟩
  · rintro ⟨s, hs, h⟩
    obtain ⟨x, -, hx⟩ := Ultrafilter.eq_pure_of_finite_mem hs h
    exact ⟨x, hx⟩
  · intro α _
    obtain ⟨U, hU⟩ := Ultrafilter.exists_le (Filter.cofinite : Filter α)
    refine ⟨U, hU, fun a ha => ?_⟩
    have h : ({a}ᶜ : Set α) ∈ U := hU (Set.finite_singleton a).compl_mem_cofinite
    rw [ha, Ultrafilter.mem_pure] at h
    simp at h
