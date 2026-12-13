-- Upstream: statements/mo-508583.lean (declaration OMA.S_mo_508583.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_508583
import Mathlib

open OMA.S_mo_508583

theorem OMA.solution : type_of% @OMA.S_mo_508583.main := by
  intro L _ _
  refine ⟨{ add := fun a b => a ⊔ b, zero := ⊥, mul := fun a b => a ⊓ b, one := ⊤, add_assoc := fun a b c => sup_assoc a b c, zero_add := fun a => bot_sup_eq a, add_zero := fun a => sup_bot_eq a, add_comm := fun a b => sup_comm a b, left_distrib := fun a b c => inf_sup_left a b c, right_distrib := fun a b c => inf_sup_right a b c, zero_mul := fun a => bot_inf_eq a, mul_zero := fun a => inf_bot_eq a, mul_assoc := fun a b c => inf_assoc a b c, one_mul := fun a => top_inf_eq a, mul_one := fun a => inf_top_eq a, mul_comm := fun a b => inf_comm a b, nsmul := fun n a => if n = 0 then ⊥ else a, nsmul_zero := fun a => rfl, nsmul_succ := ?_, npow := fun n a => if n = 0 then ⊤ else a, npow_zero := fun a => rfl, npow_succ := ?_ }, fun _ _ => rfl, rfl, fun _ _ => rfl, rfl, fun a => sup_idem a, fun a => inf_idem a⟩
  · intro n a
    show (if n + 1 = 0 then ⊥ else a) = (if n = 0 then ⊥ else a) ⊔ a
    by_cases h : n = 0 <;> simp [h]
  · intro n a
    show (if n + 1 = 0 then ⊤ else a) = (if n = 0 then ⊤ else a) ⊓ a
    by_cases h : n = 0 <;> simp [h]
