-- Upstream: statements/mo-17122.lean (declaration OMA.S_mo_17122.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_17122
import Mathlib

open OMA.S_mo_17122
open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_17122.main := by
  intro A B _ _ _ s hs
  have hsa : ∀ a : A, s (algebraMap A B a) = a := fun a => by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, hs, smul_eq_mul, mul_one]
  let r : B ⊗[A] B →ₗ[A] B := TensorProduct.lift ((LinearMap.lsmul A B).compl₁₂ s LinearMap.id)
  have hr : ∀ x y : B, r (x ⊗ₜ y) = s x • y := fun x y => by simp [r]
  let h2 : (B ⊗[A] B) ⊗[A] B →ₗ[A] B ⊗[A] B :=
    TensorProduct.lift ((LinearMap.lsmul A (B ⊗[A] B)).compl₁₂ s LinearMap.id) ∘ₗ
      (TensorProduct.assoc A B B B).toLinearMap
  have hh2 : ∀ x y z : B, h2 ((x ⊗ₜ y) ⊗ₜ z) = s x • (y ⊗ₜ z) := fun x y z => by simp [h2]
  have hd0 : ∀ b : B, d0 A B b = (1 : B) ⊗ₜ[A] b - b ⊗ₜ[A] (1 : B) := fun b => rfl
  have hd1 : ∀ x y : B, d1 A B (x ⊗ₜ y) = ((1 : B) ⊗ₜ[A] x) ⊗ₜ[A] y -
      (x ⊗ₜ[A] (1 : B)) ⊗ₜ[A] y + (x ⊗ₜ[A] y) ⊗ₜ[A] (1 : B) := fun x y => by
    simp [d1]
  refine ⟨fun x y hxy => ?_, le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · have := congrArg s hxy
    simpa [hsa] using this
  · intro b hb
    rw [LinearMap.mem_ker, hd0, sub_eq_zero] at hb
    have := congrArg r hb
    rw [hr, hr, hs, one_smul] at this
    exact ⟨s b, by rw [Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one]; exact this.symm⟩
  · rintro _ ⟨a, rfl⟩
    rw [LinearMap.mem_ker, hd0, Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one,
      TensorProduct.tmul_smul, TensorProduct.smul_tmul', sub_self]
  · intro x hx
    rw [LinearMap.mem_ker] at hx
    have key : ∀ x, h2 (d1 A B x) + d0 A B (r x) = x := by
      intro x
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul x y =>
        rw [hd1, map_add, map_sub, hh2, hh2, hh2, hs, one_smul, hr, hd0,
          TensorProduct.tmul_smul, ← TensorProduct.smul_tmul']
        abel
      | add x y hx hy =>
        simp only [map_add]
        rw [add_add_add_comm, hx, hy]
    exact ⟨r x, by have := key x; rwa [hx, map_zero, zero_add] at this⟩
  · rintro _ ⟨b, rfl⟩
    rw [LinearMap.mem_ker, hd0, map_sub, hd1, hd1]
    abel
