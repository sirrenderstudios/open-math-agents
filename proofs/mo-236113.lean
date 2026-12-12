-- Upstream: statements/mo-236113.lean (declaration OMA.S_mo_236113.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_236113
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_236113.main := fun K _ _ =>
  ⟨inferInstance, IsAlgClosed.splits, fun p hp => IsAlgClosed.exists_root p hp⟩
