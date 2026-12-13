-- Upstream: statements/mo-457896.lean (declaration OMA.S_mo_457896.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_457896
import Mathlib

open OMA.S_mo_457896

theorem OMA.solution : type_of% @OMA.S_mo_457896.main := by
  intro A _ _ u
  have h1 : star (u : A) * u = 1 := u.2.1
  have h2 : (u : A) * star (u : A) = 1 := u.2.2
  have e : ∀ y : A, star (u : A) * ((u : A) * y) = y := fun y => by rw [← mul_assoc, h1, one_mul]
  have e' : ∀ y : A, (u : A) * (star (u : A) * y) = y := fun y => by rw [← mul_assoc, h2, one_mul]
  refine ⟨{ toFun := fun x => (u : A) * x * star (u : A), invFun := fun x => star (u : A) * x * (u : A), left_inv := ?_, right_inv := ?_, map_mul' := ?_, map_add' := ?_, map_star' := ?_ }, fun _ => rfl, fun _ => rfl⟩
  · intro x
    simp [mul_assoc, h1, h2, e, e']
  · intro x
    simp [mul_assoc, h1, h2, e, e']
  · intro x y
    simp [mul_assoc, e]
  · intro x y
    simp [mul_add, add_mul]
  · intro x
    simp [mul_assoc, star_mul]
