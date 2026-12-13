-- Upstream: statements/mo-107405.lean (declaration OMA.S_mo_107405.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_107405
import Mathlib

open OMA.S_mo_107405

theorem OMA.solution : type_of% @OMA.S_mo_107405.main := by
  intro A ι _ _ c C D h
  refine ⟨fun _ i => inferInstance, fun H => ⟨fun {Z} g₁ g₂ e => ?_⟩⟩
  ext i
  rw [← CategoryTheory.cancel_epi (h.f i)]
  simpa using congrArg (fun φ => φ.f i) e
