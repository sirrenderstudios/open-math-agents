-- Upstream: statements/mo-180750.lean (declaration OMA.S_mo_180750.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_180750
import Mathlib

open OMA.S_mo_180750

theorem OMA.solution : type_of% @OMA.S_mo_180750.main := by
  intro V _ _ d u w φ
  haveI : FiniteDimensional ℂ V := Module.Finite.of_basis u.toBasis
  set v := (InnerProductSpace.toDual ℂ V).symm (LinearMap.toContinuousLinearMap φ) with hv
  have key : ∀ x, φ x = inner ℂ v x := fun x => by
    rw [hv, InnerProductSpace.toDual_symm_apply]; rfl
  have h : ∀ b : OrthonormalBasis (Fin d) ℂ V, ∑ i : Fin d, ‖φ (b i)‖ ^ 2 = ‖v‖ ^ 2 := fun b => by
    rw [← b.sum_sq_norm_inner_left]
    simp [key]
  rw [h u, h w]
