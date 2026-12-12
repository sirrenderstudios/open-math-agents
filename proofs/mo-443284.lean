-- Upstream: statements/mo-443284.lean (declaration OMA.S_mo_443284.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_443284
import Mathlib

open OMA.S_mo_443284
open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_443284.main := by
  intro k A₁ A₂ _ _ _ _ _ _ _
  have ha1 : Function.Injective (algebraMap k A₁) := (algebraMap k A₁).injective
  have ha2 : Function.Injective (algebraMap k A₂) := (algebraMap k A₂).injective
  refine ⟨{ toFun := fun p => Algebra.TensorProduct.congr p.1 p.2,
            map_one' := Algebra.TensorProduct.congr_refl,
            map_mul' := ?_ }, ?_, fun _ _ => rfl⟩
  · intro p q
    refine AlgEquiv.ext fun x => ?_
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp
    | add x y hx hy => simp only [map_add, hx, hy]
  · intro p q h
    refine Prod.ext (AlgEquiv.ext fun a => ?_) (AlgEquiv.ext fun b => ?_)
    · have h1 := congrArg (fun e => e (a ⊗ₜ[k] (1 : A₂))) h
      simp at h1
      exact Algebra.TensorProduct.includeLeft_injective (S := k) ha2 (by simpa [Algebra.TensorProduct.includeLeft_apply] using h1)
    · have h1 := congrArg (fun e => e ((1 : A₁) ⊗ₜ[k] b)) h
      simp at h1
      exact Algebra.TensorProduct.includeRight_injective (R := k) ha1 (by simpa [Algebra.TensorProduct.includeRight_apply] using h1)
