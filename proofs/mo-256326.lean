-- Upstream: statements/mo-256326.lean (declaration OMA.S_mo_256326.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_256326
import Mathlib

open OMA.S_mo_256326

theorem OMA.solution : type_of% @OMA.S_mo_256326.main := by
  intro n _
  exact MvPolynomial.esymmAlgHom_fin_bijective ℂ n
