import OMAStatements.S_mo_142304
import Mathlib

open CategoryTheory
theorem OMA.solution : type_of% @OMA.S_mo_142304.main := by
  intro C _ _ S hS _ B
  refine ⟨fun a b h => (cancel_epi S.g).1 h, fun k => ⟨fun hk => ⟨hS.desc k hk, hS.g_desc k hk⟩, ?_⟩⟩
  rintro ⟨h, rfl⟩
  rw [← Category.assoc, S.zero, Limits.zero_comp]
