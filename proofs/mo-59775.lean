import OMAStatements.S_mo_59775
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_59775.main := by
  classical
  refine ⟨fun S => ⟨fun n => decide (n ∈ S), fun n _ => decide (n ∈ S), fun n x => rfl,
    fun n x => by simp⟩, fun f e => ⟨e, ?_⟩⟩
  cases h : f e e <;> simp
