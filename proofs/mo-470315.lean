-- Upstream: statements/mo-470315.lean (declaration OMA.S_mo_470315.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_470315
import Mathlib

open OMA.S_mo_470315

theorem OMA.solution : type_of% @OMA.S_mo_470315.main := by
  intro G k M _ _ _ _
  refine ⟨
    { toFun := fun g => AddMonoidAlgebra.domCongr k k (DistribMulAction.toAddEquiv M g)
      map_one' := ?_
      map_mul' := ?_ }, ?_⟩
  · ext m
    simp
  · intro g h
    ext m
    simp [mul_smul]
  · intro g m r
    simp
