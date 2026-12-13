import OMAStatements.S_mo_219104
import Mathlib

open scoped TensorProduct
theorem OMA.solution : type_of% @OMA.S_mo_219104.main := by
  intro G k V W _ _ _ _ _ _ _ _ ρ σ
  refine ⟨fun g h => ?_, fun g => ?_, fun g => ?_⟩
  · unfold OMA.S_mo_219104.repChar
    have e : ((ρ (h * g * h⁻¹) : V ≃ₗ[k] V) : V →ₗ[k] V)
        = (ρ h : V →ₗ[k] V) * ((ρ g : V →ₗ[k] V) * (ρ h⁻¹ : V →ₗ[k] V)) := by
      ext v; simp [map_mul, mul_assoc]
    rw [e, LinearMap.trace_mul_comm]
    congr 1
    ext v
    simp
  · unfold OMA.S_mo_219104.repChar
    exact LinearMap.trace_prodMap' _ _
  · unfold OMA.S_mo_219104.repChar
    exact LinearMap.trace_tensorProduct' _ _
