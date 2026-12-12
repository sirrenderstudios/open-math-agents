-- Upstream: statements/mo-275758.lean (declaration OMA.S_mo_275758.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_275758
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_275758.main := by
  intro R S M _ _ _ _ _ _ _
  exact ⟨KaehlerDifferential.linearMapEquivDerivation R S, fun f => rfl⟩
