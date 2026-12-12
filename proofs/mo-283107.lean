-- Upstream: statements/mo-283107.lean (declaration OMA.S_mo_283107.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_283107
import Mathlib

open OMA.S_mo_283107

theorem OMA.solution : type_of% @OMA.S_mo_283107.main := by
  intro A B _ _ _
  refine ⟨fun b => ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> ext <;>
    simp [counit, comul, mul_assoc, mul_comm, mul_left_comm]
