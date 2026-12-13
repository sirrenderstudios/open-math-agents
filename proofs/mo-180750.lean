-- Upstream: statements/mo-180750.lean (declaration OMA.S_mo_180750.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_180750
import Mathlib

open OMA.S_mo_180750

theorem OMA.solution : type_of% @OMA.S_mo_180750.main := by
  intro V _ _ d u w φ
  haveI : FiniteDimensional ℂ V := u.toBasis.finiteDimensional_of_finite
  haveI : CompleteSpace V := FiniteDimensional.complete ℂ V
  have key : ∀ b : OrthonormalBasis (Fin d) ℂ V, ∑ i : Fin d, ‖φ (b i)‖ ^ 2 =
      ‖(InnerProductSpace.toDual ℂ V).symm (LinearMap.toContinuousLinearMap φ)‖ ^ 2 := by
    intro b
    rw [← b.sum_sq_norm_inner_right ((InnerProductSpace.toDual ℂ V).symm (LinearMap.toContinuousLinearMap φ))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← norm_inner_symm, InnerProductSpace.toDual_symm_apply]
    rfl
  rw [key u, key w]
