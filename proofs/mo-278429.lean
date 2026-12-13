-- Upstream: statements/mo-278429.lean (declaration OMA.S_mo_278429.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_278429
import Mathlib

open OMA.S_mo_278429

open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_278429.main := by
  refine ⟨fun M N L _ _ _ => ?_, fun M N _ _ => ?_⟩
  · let toF : ((M ⊗[ℕ] N) →+ L) → (M →+ (N →+ L)) := fun f =>
      { toFun := fun m =>
          { toFun := fun n => f (m ⊗ₜ[ℕ] n)
            map_zero' := by simp
            map_add' := fun a b => by rw [TensorProduct.tmul_add, map_add] }
        map_zero' := by refine AddMonoidHom.ext (fun n => ?_); simp
        map_add' := fun a b => by
          refine AddMonoidHom.ext (fun n => ?_)
          simp [TensorProduct.add_tmul] }
    let invF : (M →+ (N →+ L)) → ((M ⊗[ℕ] N) →+ L) := fun g =>
      (TensorProduct.lift (LinearMap.mk₂ ℕ (fun m n => g m n)
        (fun a b n => by simp) (fun c m n => by simp [map_nsmul])
        (fun m a b => by simp) (fun c m n => by simp [map_nsmul]))).toAddMonoidHom
    refine ⟨⟨toF, invF, fun f => ?_, fun g => ?_⟩, fun f m n => rfl⟩
    · refine AddMonoidHom.ext (fun x => ?_)
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul m n => simp [toF, invF]
      | add x y hx hy => simp_all
    · refine AddMonoidHom.ext (fun m => AddMonoidHom.ext (fun n => ?_))
      simp [toF, invF]
  · exact ⟨(TensorProduct.equivOfCompatibleSMul ℕ ℤ ℕ M N).symm.toAddEquiv, fun m n => (LinearEquiv.symm_apply_eq _).2 rfl⟩
