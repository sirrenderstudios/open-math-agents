import OMAStatements.S_mo_291031
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_291031.main := by
  intro A _
  exact ⟨fun h M _ _ => inferInstance, fun h => h A⟩
