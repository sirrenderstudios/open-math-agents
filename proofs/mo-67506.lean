-- Upstream: statements/mo-67506.lean (declaration OMA.S_mo_67506.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_67506
import Mathlib

open OMA.S_mo_67506

theorem OMA.solution : type_of% @OMA.S_mo_67506.main := by
  intro y hy
  have hc : 0 < Real.pi / y ^ 2 := by positivity
  have hs : Summable (fun j : ℕ => (j : ℝ) ^ 2 * Real.exp (-Real.pi * (j : ℝ) ^ 2 / y ^ 2)) := by
    refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_)
      (Real.summable_pow_mul_exp_neg_nat_mul 2 hc)
    gcongr
    have h1 : (j : ℝ) ≤ (j : ℝ) ^ 2 := by
      rcases Nat.eq_zero_or_pos j with h | h
      · simp [h]
      · have : (1 : ℝ) ≤ j := by exact_mod_cast h
        nlinarith
    have : Real.pi / y ^ 2 * (j : ℝ) ≤ Real.pi / y ^ 2 * (j : ℝ) ^ 2 := by gcongr
    have e : -Real.pi * (j : ℝ) ^ 2 / y ^ 2 = -(Real.pi / y ^ 2 * (j : ℝ) ^ 2) := by ring
    rw [e]
    have e2 : -(Real.pi / y ^ 2) * (j : ℝ) = -(Real.pi / y ^ 2 * (j : ℝ)) := by ring
    rw [e2]
    linarith
  refine ⟨hs, mul_pos (by positivity) ?_⟩
  exact hs.tsum_pos (fun j => by positivity) 1 (by positivity)
