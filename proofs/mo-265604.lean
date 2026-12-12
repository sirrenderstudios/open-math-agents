-- Upstream: statements/mo-265604.lean (declaration OMA.S_mo_265604.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_265604
import Mathlib

open OMA.S_mo_265604

theorem OMA.solution : type_of% @OMA.S_mo_265604.main := by
  intro k A M _ _ _ _ _
  exact ⟨(Algebra.TensorProduct.liftEquiv (R := k) (S := k)).symm.trans
    (Equiv.subtypeEquivRight fun _ => Iff.rfl), fun _ => rfl⟩
