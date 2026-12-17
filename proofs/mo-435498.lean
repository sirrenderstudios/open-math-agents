-- Upstream: statements/mo-435498.lean (declaration OMA.S_mo_435498.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_435498
import Mathlib

open OMA.S_mo_435498

theorem OMA.solution : type_of% @OMA.S_mo_435498.main := by
  refine ⟨fun F => ?_⟩
  have hf := congrArg Operator.Hom.base F.factors
  have col : ∀ i : Fin 2, mixed.color i = F.middle.1 := by
    intro i
    have := congrFun hf i
    change (F.left.base i).bind _ = some i at this
    cases h : F.left.base i with
    | none => rw [h] at this; cases this
    | some j => exact F.inert.2 i j h
  have h0 := col 0
  have h1 := col 1
  rw [← h1] at h0
  exact absurd h0 (by decide)
