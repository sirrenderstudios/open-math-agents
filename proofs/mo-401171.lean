-- Upstream: statements/mo-401171.lean (declaration OMA.S_mo_401171.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_401171
import Mathlib

open OMA.S_mo_401171

theorem OMA.solution : type_of% @OMA.S_mo_401171.main := by
  intro A _ n
  have h1 : ∀ v : Fin n → A, matAct (1 : Matrix (Fin n) (Fin n) ℤ) v = v := by
    intro v
    funext i
    simp only [matAct]
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · intro h
      exact absurd (Finset.mem_univ i) h
  have h2 : ∀ (M N : Matrix (Fin n) (Fin n) ℤ) (v : Fin n → A),
      matAct (M * N) v = matAct M (matAct N v) := by
    intro M N v
    funext i
    have hs : ∀ (a : A) (s : Finset (Fin n)) (f : Fin n → ℤ), a ^ (∑ k ∈ s, f k) = ∏ k ∈ s, a ^ f k := by
      intro a s f
      refine Finset.induction_on s (by simp) ?_
      intro k s hk ih
      rw [Finset.sum_insert hk, Finset.prod_insert hk, zpow_add, ih]
    have hp : ∀ (s : Finset (Fin n)) (g : Fin n → A) (m : ℤ), (∏ k ∈ s, g k) ^ m = ∏ k ∈ s, g k ^ m := by
      intro s g m
      refine Finset.induction_on s (by simp) ?_
      intro k s hk ih
      rw [Finset.prod_insert hk, Finset.prod_insert hk, mul_zpow, ih]
    simp only [matAct, Matrix.mul_apply, hs, hp, ← zpow_mul]
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun k _ => Finset.prod_congr rfl fun j _ => ?_
    rw [mul_comm]
  refine ⟨h1, h2, ?_, ?_, ?_⟩
  · intro M v w
    funext i
    simp only [matAct, Pi.mul_apply, mul_zpow, Finset.prod_mul_distrib]
  · intro M
    rw [Function.bijective_iff_has_inverse]
    refine ⟨matAct (M⁻¹).1, fun v => ?_, fun v => ?_⟩
    · rw [← h2, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
        Matrix.SpecialLinearGroup.coe_one, h1]
    · rw [← h2, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
        Matrix.SpecialLinearGroup.coe_one, h1]
  · intro B M v hv i
    exact Subgroup.prod_mem B fun j _ => Subgroup.zpow_mem B (hv j) _
