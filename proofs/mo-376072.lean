-- Upstream: statements/mo-376072.lean (declaration OMA.S_mo_376072.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_376072
import Mathlib

open OMA.S_mo_376072

theorem OMA.solution : type_of% @OMA.S_mo_376072.main := by
  refine ⟨fun p q hpq t₁ t₂ h1 h2 h3 h4 hT => ?_, fun a b c ha hd => ?_⟩
  · obtain ⟨⟨m, hm⟩, ⟨n, hn⟩⟩ := hT
    simp only at hm hn
    have hb : p * Int.gcdA p q + q * Int.gcdB p q = 1 := by
      have := Int.gcd_eq_gcd_ab p q
      rw [hpq, Nat.cast_one] at this
      linarith
    have hb' : (p : ℝ) * Int.gcdA p q + q * Int.gcdB p q = 1 := by exact_mod_cast hb
    have hk : t₁ - t₂ = ((m * Int.gcdA p q + n * Int.gcdB p q : ℤ) : ℝ) := by
      push_cast
      rw [← hm, ← hn]
      linear_combination -(t₁ - t₂) * hb'
    have h5 : ((m * Int.gcdA p q + n * Int.gcdB p q : ℤ) : ℝ) < 1 := by linarith
    have h6 : (-1 : ℝ) < ((m * Int.gcdA p q + n * Int.gcdB p q : ℤ) : ℝ) := by linarith
    have h7 : m * Int.gcdA p q + n * Int.gcdB p q < 1 := by exact_mod_cast h5
    have h8 : -1 < m * Int.gcdA p q + n * Int.gcdB p q := by exact_mod_cast h6
    have h9 : m * Int.gcdA p q + n * Int.gcdB p q = 0 := by omega
    rw [h9] at hk
    simp at hk
    linarith
  · obtain ⟨N, hN⟩ := exists_nat_gt (|b| / a)
    have hNa : |b| < N * a := (div_lt_iff₀ ha).1 hN
    have hb1 := neg_abs_le b
    have hpos : ∀ x : ℝ, 0 < a * x ^ 2 + 2 * b * x * 1 + c * 1 ^ 2 := by
      intro x
      have : 0 < a * (a * x ^ 2 + 2 * b * x * 1 + c * 1 ^ 2) := by
        nlinarith [sq_nonneg (a * x + b)]
      exact pos_of_mul_pos_right this ha.le
    refine ⟨fun k => (((N + k : ℕ) : ℤ), 1), fun k => by simp, fun k => ?_, fun k => ?_⟩
    · unfold geoLen
      apply Real.sqrt_pos.2
      push_cast
      exact hpos _
    · unfold geoLen
      apply Real.sqrt_lt_sqrt
      · push_cast
        exact (hpos _).le
      · push_cast
        have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
        nlinarith
