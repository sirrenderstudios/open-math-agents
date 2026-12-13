-- Upstream: statements/mo-237583.lean (declaration OMA.S_mo_237583.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_237583
import Mathlib

open OMA.S_mo_237583

theorem OMA.solution : type_of% @OMA.S_mo_237583.main := by
  refine ⟨fun k _ A _ _ _ X Y _ _ _ _ _ _ hA hX hY => ⟨fun e => ?_⟩,
    fun k _ A _ _ X Y _ _ _ _ => ⟨TensorProduct.AlgebraTensorModule.distribBaseChange k A X Y,
      fun a x y => rfl⟩⟩
  have h := e.finrank_eq
  simp only [Module.finrank_tensorProduct] at h
  set a := Module.finrank k A
  set x := Module.finrank k X
  set y := Module.finrank k Y
  have hp : 0 < a * (x * y) := by positivity
  have h' : a * (x * y) * a = a * (x * y) * 1 := by
    rw [mul_one]
    calc a * (x * y) * a = a * x * (a * y) := by ring
      _ = a * (x * y) := h
  have := Nat.eq_of_mul_eq_mul_left hp h'
  omega
