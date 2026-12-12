-- Upstream: statements/mo-244271.lean (declaration OMA.S_mo_244271.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_244271
import Mathlib

open OMA.S_mo_244271

theorem OMA.solution : type_of% @OMA.S_mo_244271.main := by
  intro B _ _ E hE
  have h : interior (E : Set B) = ∅ := by
    by_contra h
    exact hE (Submodule.eq_top_of_nonempty_interior' E (Set.nonempty_iff_ne_empty.2 h))
  exact ⟨h, fun hc => hc.isNowhereDense_iff.2 h⟩
