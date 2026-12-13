import OMAStatements.S_mo_353561
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_353561.main := by
  intro G _ _ p _ h
  exact ⟨h.isNilpotent, fun hn => by haveI := hn; exact h.center_nontrivial⟩
