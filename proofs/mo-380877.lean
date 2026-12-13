import OMAStatements.S_mo_380877
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_380877.main := by
  intro F G _ _ _ h
  haveI : NeZero (Nat.card G : F) := ⟨by rwa [Nat.card_eq_fintype_card]⟩
  infer_instance
