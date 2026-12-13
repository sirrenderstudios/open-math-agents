-- Upstream: statements/mo-270497.lean (declaration OMA.S_mo_270497.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_270497
import Mathlib

open OMA.S_mo_270497

theorem OMA.solution : type_of% @OMA.S_mo_270497.main := by
  refine ⟨fun G _ _ => ?_, fun G _ _ => ?_⟩
  · exact Monoid.exponent_dvd_of_forall_pow_eq_one fun g => pow_card_eq_one
  · rw [IsCyclic.iff_exponent_eq_card, Nat.card_eq_fintype_card]
