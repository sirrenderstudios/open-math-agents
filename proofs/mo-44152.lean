-- Upstream: statements/mo-44152.lean (declaration OMA.S_mo_44152.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_44152
import Mathlib

open OMA.S_mo_44152

theorem OMA.solution : type_of% @OMA.S_mo_44152.main := by
  intro K _ _ q q' hq
  refine ⟨by simp [derivCoeff], ?_, ?_⟩
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hqm : q ^ (m + 1) ≠ 0 := pow_ne_zero _ hq
    simp only [derivCoeff]
    push_cast
    rw [pow_succ, pow_succ, Nat.factorial_succ]
    push_cast
    field_simp
  · intro N
    induction N with
    | zero => simp
    | succ N ih =>
      have hf : (N.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
      have hn : ((N : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero N
      have e : 1 - q' * q⁻¹ = (-1) * (q' - q) / q := by
        field_simp
        ring
      have term : derivCoeff q (N + 1) / ((N + 1).factorial : K) * (q' - q) ^ (N + 1)
          = -((1 - q' * q⁻¹) ^ (N + 1) / ((N + 1 : ℕ) : K)) := by
        simp only [derivCoeff]
        rw [e, div_pow, mul_pow, Nat.factorial_succ, pow_succ (-1 : K) N]
        push_cast
        field_simp
      rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega), ih, term]
      ring
