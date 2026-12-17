-- Upstream: statements/mo-140448.lean (declaration OMA.S_mo_140448.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_140448
import Mathlib

open OMA.S_mo_140448

theorem OMA.solution : type_of% @OMA.S_mo_140448.main := by
  classical
  refine ⟨⟨fun n black white => Finset.univ.filter (HasPassport black white), ?_⟩, ?_, ?_⟩
  · intro n black white p
    simp
  · refine ⟨?_, ?_, ?_, ?_⟩
    · decide
    · decide
    · decide
    · rfl
  · refine ⟨Equiv.swap 0 1 * Equiv.swap 4 6 * Equiv.swap 5 7, ?_, ?_⟩ <;> decide
