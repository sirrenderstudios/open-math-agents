import OMAStatements.S_mo_402588
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_402588.main := by
  intro G A _ _ a h
  exact h.range_finite
