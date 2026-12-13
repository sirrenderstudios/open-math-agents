-- Upstream: statements/mo-104250.lean (declaration OMA.S_mo_104250.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_104250
import Mathlib

open OMA.S_mo_104250

theorem OMA.solution : type_of% @OMA.S_mo_104250.main := by
  intro V _ _ J hJ
  intro Jc
  have hJc : Jc = J.baseChange ℂ := rfl
  have h1 : ∀ w, Jc (Jc w) = -w := by
    intro w
    rw [hJc]
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul z v => rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, hJ, TensorProduct.tmul_neg]
    | add x y hx hy => rw [map_add, map_add, hx, hy, neg_add]
  refine ⟨h1, fun w => map_smul Jc _ w, fun w => ?_⟩
  rw [map_smul, h1, smul_smul, Complex.I_mul_I, neg_smul, one_smul, neg_neg]
