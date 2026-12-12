-- Upstream: statements/mo-457896.lean (declaration OMA.S_mo_457896.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_457896
import Mathlib

open OMA.S_mo_457896

theorem OMA.solution : type_of% @OMA.S_mo_457896.main := by
  intro A _ _ u
  have hu1 : star (u : A) * (u : A) = 1 := u.2.1
  have hu2 : (u : A) * star (u : A) = 1 := u.2.2
  have h1 : ∀ y : A, star (u : A) * ((u : A) * y) = y := by
    intro y; rw [← mul_assoc, hu1, one_mul]
  have h2 : ∀ y : A, (u : A) * (star (u : A) * y) = y := by
    intro y; rw [← mul_assoc, hu2, one_mul]
  refine ⟨{ toFun := fun x => (u : A) * x * star (u : A)
            invFun := fun x => star (u : A) * x * (u : A)
            left_inv := ?_
            right_inv := ?_
            map_mul' := ?_
            map_add' := ?_
            map_star' := ?_ }, fun x => rfl, fun x => rfl⟩
  · intro x; simp [mul_assoc, h1, hu1]
  · intro x; simp [mul_assoc, h2, hu2]
  · intro x y; simp [mul_assoc, h1]
  · intro x y; simp [mul_add, add_mul]
  · intro x; simp [star_mul, mul_assoc]
