-- Upstream: statements/mo-144285.lean (declaration OMA.S_mo_144285.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
-- The statement is false: at p = 2, t = 1/3 the two sides are -9 and -8.
import OMAStatements.S_mo_144285
import Mathlib

open OMA.S_mo_144285

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_144285.main) := by
  intro h
  have := h 2 (1/3) Nat.prime_two (by norm_num)
    (by norm_num [modelDenominator, eulerDenominator])
    (by norm_num [modelDenominator, eulerDenominator, reflect])
  norm_num [zetaQuotient, goodDenominator, modelDenominator, eulerDenominator, reflect] at this
