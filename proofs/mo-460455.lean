-- Upstream: statements/mo-460455.lean (declaration OMA.S_mo_460455.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_460455
import Mathlib

open OMA.S_mo_460455

theorem OMA.solution : type_of% @OMA.S_mo_460455.main := by
  constructor
  · intro A _ _ u a
    exact spectrum.units_conjugate
  · intro H _ _ u J
    exact ⟨(J.trans u).trans (J.trans u), fun x => rfl⟩
