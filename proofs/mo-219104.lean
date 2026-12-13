-- Upstream: statements/mo-219104.lean (declaration OMA.S_mo_219104.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_219104
import Mathlib

open OMA.S_mo_219104

theorem OMA.solution : type_of% @OMA.S_mo_219104.main := by
  intro G k V W _ _ _ _ _ _ _ _ ρ σ
  refine ⟨?_, ?_, ?_⟩
  · intro g h
    unfold repChar
    have e : ((ρ (h * g * h⁻¹) : V ≃ₗ[k] V) : V →ₗ[k] V) =
        (ρ h : V →ₗ[k] V) * ((ρ g : V →ₗ[k] V) * (ρ h⁻¹ : V →ₗ[k] V)) := by
      ext v
      simp [mul_assoc]
    have e2 : (ρ h⁻¹ : V →ₗ[k] V) * (ρ h : V →ₗ[k] V) = 1 := by
      ext v
      show ρ h⁻¹ (ρ h v) = v
      rw [← LinearEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one]
      rfl
    rw [e, LinearMap.trace_mul_comm, mul_assoc, e2, mul_one]
  · intro g
    exact LinearMap.trace_prodMap' _ _
  · intro g
    exact LinearMap.trace_tensorProduct' _ _
