import OMAStatements.S_mo_309609

/-!
Square roots of power series with unit constant term in characteristic not 2.

Write `c` for the constant coefficient of `u` and `a n = c⁻¹ * coeff n u`, so `a 0 = 1`.
We build the coefficients `w` of a square root of `∑ a n X^n` by the classical recursion
`w 0 = 1` and `w (n+1) = (a (n+1) - ∑_{x < n} w (x+1) * w (n-x)) / 2`, which uses that `2`
is invertible.  Expanding `coeff (n+1) (W * W)` over the antidiagonal and peeling off the two
end terms `w 0 * w (n+1)` and `w (n+1) * w 0` gives exactly `2 * w (n+1) + ∑_{x<n} …`, which
equals `a (n+1)` by the recursion.  Hence `W ^ 2 = C c⁻¹ * u`, `W` has constant term `1`,
and `u = C c * W ^ 2`.
-/

/-- Coefficients of the square root of `∑ a n X^n` (assuming `a 0 = 1`). -/
noncomputable def OMA.sqrtCoeff309609 {k : Type} [Field k] (a : ℕ → k) : ℕ → k
  | 0 => 1
  | n + 1 => (a (n + 1) - ∑ x ∈ Finset.range n,
      OMA.sqrtCoeff309609 a (min (x + 1) n) * OMA.sqrtCoeff309609 a (n - x)) / 2
termination_by n => n
decreasing_by all_goals omega

theorem OMA.sqrtCoeff309609_succ {k : Type} [Field k] (a : ℕ → k) (n : ℕ) :
    OMA.sqrtCoeff309609 a (n + 1) = (a (n + 1) - ∑ x ∈ Finset.range n,
      OMA.sqrtCoeff309609 a (x + 1) * OMA.sqrtCoeff309609 a (n - x)) / 2 := by
  rw [OMA.sqrtCoeff309609]
  congr 2
  apply Finset.sum_congr rfl
  intro x hx
  have hx' : x < n := Finset.mem_range.mp hx
  rw [min_eq_left (by omega)]

theorem OMA.sqrtCoeff309609_sq {k : Type} [Field k] (h2 : (2 : k) ≠ 0) (a : ℕ → k)
    (ha : a 0 = 1) (m : ℕ) :
    PowerSeries.coeff m (PowerSeries.mk (OMA.sqrtCoeff309609 a) *
      PowerSeries.mk (OMA.sqrtCoeff309609 a)) = a m := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [PowerSeries.coeff_mk]
  cases m with
  | zero =>
    simp [ha, OMA.sqrtCoeff309609]
  | succ n =>
    rw [Finset.sum_range_succ', Finset.sum_range_succ]
    have h0 : OMA.sqrtCoeff309609 a 0 = 1 := by rw [OMA.sqrtCoeff309609]
    have hs : ∑ x ∈ Finset.range n,
        OMA.sqrtCoeff309609 a (x + 1) * OMA.sqrtCoeff309609 a (n + 1 - (x + 1)) =
        ∑ x ∈ Finset.range n,
        OMA.sqrtCoeff309609 a (x + 1) * OMA.sqrtCoeff309609 a (n - x) := by
      apply Finset.sum_congr rfl
      intro x hx
      congr 2
      omega
    rw [hs, Nat.sub_zero, Nat.sub_self, h0, OMA.sqrtCoeff309609_succ a n, mul_one, one_mul]
    have key : ∀ A S : k, S + (A - S) / 2 + (A - S) / 2 = A := by
      intro A S
      have h : (A - S) / 2 + (A - S) / 2 = A - S := by
        rw [← two_mul]
        exact mul_div_cancel₀ _ h2
      rw [add_assoc, h]
      ring
    exact key _ _

theorem OMA.solution : type_of% @OMA.S_mo_309609.main := by
  intro k _ h2 u hu
  set c := PowerSeries.constantCoeff u with hc
  let a : ℕ → k := fun n => c⁻¹ * PowerSeries.coeff n u
  have ha : a 0 = 1 := by
    simp only [a]
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, ← hc]
    exact inv_mul_cancel₀ hu
  refine ⟨PowerSeries.mk (OMA.sqrtCoeff309609 a), ?_, ?_⟩
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk]
    rw [OMA.sqrtCoeff309609]
  · ext n
    rw [PowerSeries.coeff_C_mul, pow_two, OMA.sqrtCoeff309609_sq h2 a ha n]
    simp only [a]
    rw [← mul_assoc, mul_inv_cancel₀ hu, one_mul]
