-- Upstream: statements/mo-412694.lean (declaration OMA.S_mo_412694.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_412694
import Mathlib

open OMA.S_mo_412694

theorem OMA.solution : type_of% @OMA.S_mo_412694.main := by
  intro C _ F A h
  exact CategoryTheory.Endofunctor.Algebra.Initial.str_isIso h
