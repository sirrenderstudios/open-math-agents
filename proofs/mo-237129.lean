-- Upstream: statements/mo-237129.lean (declaration OMA.S_mo_237129.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_237129
import Mathlib

open Nat

theorem OMA.solution : type_of% @OMA.S_mo_237129.main := by
  intro A _ _ _ _ _ p hp hs
  have hpi : IsIdempotentElem p := hp
  have e2 : ∀ w : ℂ, Complex.exp w = ∑' n : ℕ, ((n ! : ℂ)⁻¹) * w ^ n := by
    intro w
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
    rfl
  have sm : ∀ w : ℂ, Summable (fun n : ℕ => ((n ! : ℂ)⁻¹) * w ^ n) := fun w =>
    NormedSpace.expSeries_summable' (𝕂 := ℂ) w
  have hexp : ∀ z : ℂ, NormedSpace.exp (z • p) = 1 + (Complex.exp z - 1) • p := by
    intro z
    have hpow : ∀ n : ℕ, ((n ! : ℂ)⁻¹) • (z • p) ^ n =
        (((n ! : ℂ)⁻¹) * z ^ n) • p + (((n ! : ℂ)⁻¹) * 0 ^ n) • (1 - p) := by
      intro n
      cases n with
      | zero => simp
      | succ n =>
        rw [smul_pow, hpi.pow_succ_eq, zero_pow (Nat.succ_ne_zero n), mul_zero, zero_smul,
          add_zero, smul_smul]
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
    simp only
    rw [tsum_congr hpow, Summable.tsum_add ((sm z).smul_const p) ((sm 0).smul_const (1 - p)),
      (sm z).tsum_smul_const, (sm 0).tsum_smul_const, ← e2, ← e2, Complex.exp_zero, one_smul,
      sub_smul, one_smul]
    abel
  have hmul : ∀ a b : ℂ, (1 + (a - 1) • p) * (1 + (b - 1) • p) = 1 + (a * b - 1) • p := by
    intro a b
    simp only [mul_add, add_mul, one_mul, mul_one, smul_mul_smul_comm, hp]
    module
  intro γ
  have hγ : ∀ t : ℝ, γ t = 1 + (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) - 1) • p :=
    fun t => hexp _
  have hs' : ∀ t : ℝ, star (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ))) =
      Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (t : ℂ))) := by
    intro t
    rw [Complex.star_def, ← Complex.exp_conj]
    congr 1
    simp [Complex.conj_ofReal]
    left
    exact map_ofNat (starRingEnd ℂ) 2
  have hst : ∀ c : ℂ, star (1 + (c - 1) • p) = 1 + (star c - 1) • p := by
    intro c
    rw [star_add, star_one, star_smul, hs, star_sub, star_one]
  refine ⟨hγ, fun s t => ?_, ?_, ?_, fun t => ?_⟩
  · rw [hγ, hγ, hγ, hmul, ← Complex.exp_add]
    congr 3
    push_cast
    ring
  · rw [hγ]
    simp
  · rw [hγ]
    simp [Complex.exp_two_pi_mul_I]
  · rw [hγ, hst, hs', hmul, hmul, ← Complex.exp_add, ← Complex.exp_add, neg_add_cancel,
      add_neg_cancel, Complex.exp_zero, sub_self, zero_smul, add_zero]
    exact ⟨rfl, rfl⟩
