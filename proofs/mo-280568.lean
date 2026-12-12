-- Upstream: statements/mo-280568.lean (declaration OMA.S_mo_280568.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_280568
import Mathlib

open OMA.S_mo_280568

theorem OMA.solution : type_of% @OMA.S_mo_280568.main := by
  intro R _ I n
  have key : ∀ A : Matrix (Fin (n + 1)) (Fin (n + 1)) R,
      (∀ j, A (Fin.last n) j - (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (Fin.last n) j ∈ I) →
      ∀ (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (j : Fin (n + 1)),
        (A * M) (Fin.last n) j - M (Fin.last n) j ∈ I := by
    intro A hA M j
    have e : (A * M) (Fin.last n) j - M (Fin.last n) j = ((A - 1) * M) (Fin.last n) j := by
      rw [sub_mul, one_mul, Matrix.sub_apply]
    rw [e, Matrix.mul_apply]
    exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_right _ _ (by rw [Matrix.sub_apply]; exact hA k)
  refine ⟨{ carrier := {A | ∀ j, A.val (Fin.last n) j -
              (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (Fin.last n) j ∈ I}
            mul_mem' := ?_, one_mem' := ?_, inv_mem' := ?_ }, fun A => Iff.rfl⟩
  · intro A B hA hB
    simp only [Set.mem_setOf_eq] at hA hB ⊢
    intro j
    rw [Units.val_mul]
    convert I.add_mem (key A.val hA B.val j) (hB j) using 1
    ring
  · simp
  · intro A hA
    simp only [Set.mem_setOf_eq] at hA ⊢
    intro j
    have h := key A.val hA (A⁻¹).val j
    rw [Units.mul_inv] at h
    have h2 := neg_mem h
    rwa [neg_sub] at h2
