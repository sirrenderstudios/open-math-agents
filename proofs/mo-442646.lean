-- Upstream: statements/mo-442646.lean (declaration OMA.S_mo_442646.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_442646
import Mathlib

open OMA.S_mo_442646

theorem OMA.solution : type_of% @OMA.S_mo_442646.main := by
  intro A _
  refine ⟨fun a => norm_star a, fun r a => star_smul r a, fun a => star_star a,
    fun a => CStarRing.norm_star_mul_self⟩
