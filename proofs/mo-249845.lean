-- Upstream: statements/mo-249845.lean (declaration OMA.S_mo_249845.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_249845
import Mathlib

open OMA.S_mo_249845

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_249845.main) := by
  intro h
  rw [Module.finrank_fintype_fun_eq_card] at h
  revert h
  decide
