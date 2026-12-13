-- Upstream: statements/mo-324999.lean (declaration OMA.S_mo_324999.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_324999
import Mathlib

open OMA.S_mo_324999

theorem OMA.solution : type_of% @OMA.S_mo_324999.main := by
  intro f _ hf i hi
  have h1 : (fun s => f (2 - s)) = f := funext hf
  have h2 := congrFun (iteratedDeriv_comp_const_sub i f 2) 1
  rw [h1] at h2
  norm_num [hi.neg_one_pow] at h2
  linarith
