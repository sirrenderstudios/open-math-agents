-- Upstream: statements/oeis-a180638.lean (declaration OMA.S_oeis_a180638.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_oeis_a180638
import Mathlib

namespace OMA.P_oeis_a180638

open OMA.S_oeis_a180638

lemma key (Z : ℕ) (k : ℤ) (a b : ℝ)
    (h : 0 ≤ a ∧ 0 < b ∧ a ^ 3 ≤ (Z : ℝ) ∧ (Z : ℝ) < b ^ 3 ∧
      (k : ℝ) ≤ 1.22 * Z + 3.1 * a ∧ 1.22 * Z + 3.1 * b < k + 1) :
    bound Z = k := by
  obtain ⟨ha, hb, h1, h2, h3, h4⟩ := h
  set x := (Z : ℝ) ^ (1 / 3 : ℝ) with hxdef
  have hx0 : 0 ≤ x := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hx3 : x ^ 3 = Z := by
    rw [hxdef, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
  have hxa : a ≤ x := by
    by_contra hc
    push_neg at hc
    have : x ^ 3 < a ^ 3 := pow_lt_pow_left₀ hc hx0 (by norm_num)
    linarith
  have hxb : x < b := by
    by_contra hc
    push_neg at hc
    have : b ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ hb.le hc 3
    linarith
  unfold bound
  rw [Int.floor_eq_iff]
  constructor <;> linarith

theorem main_proof : type_of% @OMA.S_oeis_a180638.main := by
  exact ⟨key 1 4 1.0 1.1 (by norm_num),
  key 2 6 1.2 1.3 (by norm_num),
  key 3 8 1.4 1.5 (by norm_num),
  key 4 9 1.5 1.6 (by norm_num),
  key 5 11 1.7 1.8 (by norm_num),
  key 6 12 1.81 1.82 (by norm_num),
  key 7 14 1.9 2.0 (by norm_num),
  key 8 15 2.00 2.01 (by norm_num),
  key 9 17 2.0 2.1 (by norm_num),
  key 10 18 2.15 2.16 (by norm_num),
  key 11 20 2.2 2.3 (by norm_num),
  key 12 21 2.2 2.3 (by norm_num),
  key 13 23 2.35 2.36 (by norm_num),
  key 14 24 2.4 2.5 (by norm_num),
  key 15 25 2.46 2.47 (by norm_num),
  key 16 27 2.5 2.6 (by norm_num),
  key 17 28 2.5 2.6 (by norm_num),
  key 18 30 2.6 2.7 (by norm_num),
  key 19 31 2.6 2.7 (by norm_num),
  key 20 32 2.71 2.72 (by norm_num),
  key 21 34 2.75 2.76 (by norm_num),
  key 22 35 2.8 2.9 (by norm_num),
  key 23 36 2.84 2.85 (by norm_num),
  key 24 38 2.88 2.89 (by norm_num),
  key 25 39 2.9 3.0 (by norm_num),
  key 26 40 2.96 2.97 (by norm_num),
  key 27 42 3.0 3.1 (by norm_num),
  key 28 43 3.0 3.1 (by norm_num),
  key 29 44 3.0 3.1 (by norm_num),
  key 30 46 3.1 3.2 (by norm_num),
  key 31 47 3.1 3.2 (by norm_num),
  key 32 48 3.1 3.2 (by norm_num),
  key 33 50 3.2 3.3 (by norm_num),
  key 34 51 3.2 3.3 (by norm_num),
  key 35 52 3.2 3.3 (by norm_num),
  key 36 54 3.3 3.4 (by norm_num),
  key 37 55 3.3 3.4 (by norm_num),
  key 38 56 3.3 3.4 (by norm_num),
  key 39 58 3.39 3.40 (by norm_num),
  key 40 59 3.4 3.5 (by norm_num),
  key 41 60 3.4 3.5 (by norm_num),
  key 42 62 3.476 3.477 (by norm_num),
  key 43 63 3.5 3.6 (by norm_num),
  key 44 64 3.5 3.6 (by norm_num),
  key 45 65 3.55 3.56 (by norm_num),
  key 46 67 3.58 3.59 (by norm_num),
  key 47 68 3.6 3.7 (by norm_num),
  key 48 69 3.63 3.64 (by norm_num),
  key 49 71 3.65 3.66 (by norm_num),
  key 50 72 3.6 3.7 (by norm_num),
  key 51 73 3.70 3.71 (by norm_num),
  key 52 75 3.73 3.74 (by norm_num),
  key 53 76 3.7 3.8 (by norm_num),
  key 54 77 3.7 3.8 (by norm_num),
  key 55 78 3.80 3.81 (by norm_num),
  key 56 80 3.8 3.9 (by norm_num),
  key 57 81 3.8 3.9 (by norm_num),
  key 58 82 3.8 3.9 (by norm_num),
  key 59 84 3.89 3.90 (by norm_num),
  key 60 85 3.9 4.0 (by norm_num),
  key 61 86 3.9 4.0 (by norm_num),
  key 62 87 3.95 3.96 (by norm_num),
  key 63 89 3.97 3.98 (by norm_num),
  key 64 90 4.0 4.1 (by norm_num),
  key 65 91 4.02 4.03 (by norm_num),
  key 66 93 4.04 4.05 (by norm_num),
  key 67 94 4.0 4.1 (by norm_num),
  key 68 95 4.0 4.1 (by norm_num),
  key 69 96 4.10 4.11 (by norm_num),
  key 70 98 4.1 4.2 (by norm_num),
  key 71 99 4.1 4.2 (by norm_num),
  key 72 100 4.1 4.2 (by norm_num),
  key 73 102 4.179 4.180 (by norm_num)⟩

end OMA.P_oeis_a180638

theorem OMA.solution : type_of% @OMA.S_oeis_a180638.main := OMA.P_oeis_a180638.main_proof
