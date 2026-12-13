-- Upstream: statements/mo-223687.lean (declaration OMA.S_mo_223687.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_223687
import Mathlib

open OMA.S_mo_223687

theorem OMA.solution : type_of% @OMA.S_mo_223687.main := by
  intro R _ n
  constructor
  · have h := MvPolynomial.prod_C_add_X_eq_sum_esymm (σ := Fin n) (R := R)
    simpa using h
  · intro k σ
    exact MvPolynomial.rename_esymm _ _ _ _
