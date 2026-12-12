-- Upstream: statements/mo-431146.lean (declaration OMA.S_mo_431146.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_431146
import Mathlib

open OMA.S_mo_431146

theorem OMA.solution : type_of% @OMA.S_mo_431146.main := by
  intro X _ _
  exact CompactT2.Projective.extremallyDisconnected StoneCech.projective
