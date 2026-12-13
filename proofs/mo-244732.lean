-- Upstream: statements/mo-244732.lean (declaration OMA.S_mo_244732.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_244732
import Mathlib

open OMA.S_mo_244732

theorem OMA.solution : type_of% @OMA.S_mo_244732.main := by
  intro C _
  constructor
  · intro H
    refine ⟨fun X Y ⟨e⟩ => (H X Y e).1, fun X e => ?_⟩
    obtain ⟨h, he⟩ := H X X e
    apply CategoryTheory.Iso.ext
    rw [he]
    simp
  · rintro ⟨h1, h2⟩ X Y e
    have h := h1 X Y ⟨e⟩
    subst h
    refine ⟨rfl, ?_⟩
    rw [h2 X e]
    simp
