import OMAStatements.S_mo_420930
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_420930.main := by
  intro k A B _ _ _ _ _ W star oneB
  refine ⟨fun x y z => ?_, fun x => ⟨?_, ?_⟩, fun x y z => ⟨?_, ?_⟩, fun c x y => ⟨?_, ?_⟩,
    fun a b => ?_⟩ <;> simp [star, oneB, mul_assoc, mul_add, add_mul]
