-- Upstream: statements/mo-479371.lean (declaration OMA.S_mo_479371.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_479371
import Mathlib

open OMA.S_mo_479371

theorem OMA.solution : type_of% @OMA.S_mo_479371.main := by
  intro R P _ _ _ I
  have h0 : ∀ (d : KaehlerDifferential R P) (a : P), a ∈ I →
      (a • d) ⊗ₜ[P] (1 : P ⧸ I) = 0 := fun d a ha => by
    rw [TensorProduct.smul_tmul]
    simp [Algebra.smul_def, Ideal.Quotient.eq_zero_iff_mem.mpr ha]
  have hl : ∀ a b : P, KaehlerDifferential.D R P (a * b) ⊗ₜ[P] (1 : P ⧸ I) =
      (a • KaehlerDifferential.D R P b) ⊗ₜ[P] (1 : P ⧸ I) +
      (b • KaehlerDifferential.D R P a) ⊗ₜ[P] (1 : P ⧸ I) := fun a b => by
    rw [Derivation.leibniz, TensorProduct.add_tmul]
  refine ⟨fun x hx => ?_, fun p a ha => ?_⟩
  · rw [pow_two] at hx
    refine Submodule.mul_induction_on hx (fun m hm n hn => ?_) (fun x y hx hy => ?_)
    · rw [hl, h0 _ _ hm, h0 _ _ hn, add_zero]
    · rw [map_add, TensorProduct.add_tmul, hx, hy, add_zero]
  · rw [hl, h0 _ _ ha, add_zero, TensorProduct.smul_tmul']
