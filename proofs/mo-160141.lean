-- Upstream: statements/mo-160141.lean (declaration OMA.S_mo_160141.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_160141
import Mathlib

open OMA.S_mo_160141

theorem OMA.solution : type_of% @OMA.S_mo_160141.main := by
  intro R L _ _ _
  refine ⟨fun c => ⟨fun x y z => ?_, fun x y z => ?_, fun r x y => ?_, fun r x y => ?_,
    fun x => ?_, fun x y z => ?_⟩, fun u => ?_⟩
  · simp only [rescaledBracket, add_lie, smul_add]
  · simp only [rescaledBracket, lie_add, smul_add]
  · simp only [rescaledBracket, smul_lie, smul_comm c r]
  · simp only [rescaledBracket, lie_smul, smul_comm c r]
  · simp only [rescaledBracket, lie_self, smul_zero]
  · have h := lie_jacobi x y z
    simp only [rescaledBracket, lie_smul, ← smul_add, h, smul_zero]
  · refine ⟨LinearEquiv.smulOfUnit u⁻¹, fun x y => ?_⟩
    simp only [rescaledBracket, LinearEquiv.smulOfUnit, LinearEquiv.coe_mk, Units.smul_def,
      smul_lie, lie_smul, smul_smul, DistribMulAction.toLinearEquiv_apply]
    congr 1
    rw [← mul_assoc, Units.mul_inv, one_mul]
