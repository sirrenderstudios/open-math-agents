-- Upstream: statements/mo-405567.lean (declaration OMA.S_mo_405567.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_405567
import Mathlib

open OMA.S_mo_405567

theorem OMA.solution : type_of% @OMA.S_mo_405567.main := by
  have h1 : ∀ (α : Type) (f : α → Set α), {a : α | a ∉ f a} ∉ Set.range f := by
    rintro α f ⟨a, ha⟩
    have h : a ∈ f a ↔ a ∈ ({a | a ∉ f a} : Set α) := by rw [ha]
    have h' : a ∈ f a ↔ ¬ a ∈ f a := h
    by_cases hh : a ∈ f a
    · exact h'.1 hh hh
    · exact hh (h'.2 hh)
  refine ⟨h1, fun α f hf => h1 α f (hf _), fun α => ⟨fun e => h1 α e (e.surjective _)⟩, fun α β j => ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  · exact fun S => j.symm_image_image S
  · exact fun T => j.image_symm_image T
  · intro z
    simp [Sym2.map_map]
  · intro z
    simp [Sym2.map_map]
