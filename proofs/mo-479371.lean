-- Upstream: statements/mo-479371.lean (declaration OMA.S_mo_479371.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_479371
import Mathlib

open OMA.S_mo_479371

theorem OMA.solution : type_of% @OMA.S_mo_479371.main := by
  intro R P _ _ _ I
  have hz : ∀ a ∈ I, ∀ m : KaehlerDifferential R P, (a • m) ⊗ₜ[P] (1 : P ⧸ I) = 0 := by
    intro a ha m
    rw [TensorProduct.smul_tmul]
    have h0 : a • (1 : P ⧸ I) = 0 := by
      rw [Algebra.smul_def, mul_one]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr ha
    rw [h0, TensorProduct.tmul_zero]
  constructor
  · intro x hx
    rw [pow_two] at hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro a ha b hb
      rw [Derivation.leibniz, TensorProduct.add_tmul, hz a ha, hz b hb, add_zero]
    · intro x y hx hy
      rw [map_add, TensorProduct.add_tmul, hx, hy, add_zero]
  · intro p a ha
    rw [Derivation.leibniz, TensorProduct.add_tmul, hz a ha, add_zero, TensorProduct.smul_tmul']
