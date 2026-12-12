-- Upstream: statements/mo-57701.lean (declaration OMA.S_mo_57701.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_57701
import Mathlib

open OMA.S_mo_57701 ExteriorAlgebra

theorem OMA.solution : type_of% @OMA.S_mo_57701.main := by
  intro R M _ _ _
  have h1 : ∀ x y : M, ι R x * ι R y = -(ι R y * ι R x) := fun x y =>
    eq_neg_of_add_eq_zero_left (ι_add_mul_swap x y)
  have e : ∀ (x : M) (zs : List M), wedgeList R (x :: zs) = ι R x * wedgeList R zs := by
    intro x zs; simp [wedgeList]
  have hA : ∀ (x : M) (ys : List M), ι R x * wedgeList R ys =
      (-1 : R) ^ ys.length • (wedgeList R ys * ι R x) := by
    intro x ys
    induction ys with
    | nil => simp [wedgeList]
    | cons y ys ih =>
      rw [e, List.length_cons]
      calc ι R x * (ι R y * wedgeList R ys) = -(ι R y * (ι R x * wedgeList R ys)) := by
            rw [← mul_assoc, h1, neg_mul, mul_assoc]
        _ = -(ι R y * ((-1 : R) ^ ys.length • (wedgeList R ys * ι R x))) := by rw [ih]
        _ = (-1 : R) ^ (ys.length + 1) • (ι R y * wedgeList R ys * ι R x) := by
            rw [mul_smul_comm, pow_succ, mul_neg_one, neg_smul, mul_assoc]
  refine ⟨h1, fun xs ys => ?_⟩
  induction xs with
  | nil => simp [wedgeList]
  | cons x xs ih =>
    rw [e, List.length_cons]
    calc ι R x * wedgeList R xs * wedgeList R ys = ι R x * (wedgeList R xs * wedgeList R ys) :=
          mul_assoc _ _ _
      _ = ι R x * ((-1 : R) ^ (xs.length * ys.length) • (wedgeList R ys * wedgeList R xs)) := by
          rw [ih]
      _ = (-1 : R) ^ (xs.length * ys.length) • ((ι R x * wedgeList R ys) * wedgeList R xs) := by
          rw [mul_smul_comm, mul_assoc]
      _ = (-1 : R) ^ (xs.length * ys.length) •
            (((-1 : R) ^ ys.length • (wedgeList R ys * ι R x)) * wedgeList R xs) := by rw [hA]
      _ = (-1 : R) ^ ((xs.length + 1) * ys.length) • (wedgeList R ys * (ι R x * wedgeList R xs)) := by
          rw [smul_mul_assoc, smul_smul, mul_assoc]
          congr 1
          ring
