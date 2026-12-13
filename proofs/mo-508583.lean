-- Upstream: statements/mo-508583.lean (declaration OMA.S_mo_508583.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_508583
import Mathlib

open OMA.S_mo_508583

theorem OMA.solution : type_of% @OMA.S_mo_508583.main := by
  intro L _ _
  refine ⟨{ add := (· ⊔ ·), zero := ⊥, mul := (· ⊓ ·), one := ⊤, add_assoc := sup_assoc, zero_add := bot_sup_eq, add_zero := sup_bot_eq, add_comm := sup_comm, mul_assoc := inf_assoc, one_mul := top_inf_eq, mul_one := inf_top_eq, mul_comm := inf_comm, left_distrib := inf_sup_left, right_distrib := inf_sup_right, zero_mul := bot_inf_eq, mul_zero := inf_bot_eq, nsmul := fun n a => @nsmulRec L ⟨⊥⟩ ⟨(· ⊔ ·)⟩ n a }, ?_⟩
  exact ⟨fun _ _ => rfl, rfl, fun _ _ => rfl, rfl, fun a => sup_idem a, fun a => inf_idem a⟩
