import OMAStatements.S_mo_337793

theorem OMA.solution : type_of% @OMA.S_mo_337793.main := by
  have hfib_even : ∀ n : ℕ, 2 ∣ Nat.fib (3 * n) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      have h3 : 3 * (k + 1) = 3 * k + 3 := by ring
      rw [h3, Nat.fib_add_two, Nat.fib_add_two]
      rcases ih with ⟨m, hm⟩
      refine ⟨m + Nat.fib (3 * k + 1), ?_⟩
      omega
  have hcos_eq : ∀ n : ℕ,
      Real.cos (Real.pi / Real.sqrt 5 * Real.goldenRatio ^ (3 * n)) =
      Real.cos (Real.pi / Real.sqrt 5 * Real.goldenConj ^ (3 * n)) := by
    intro n
    rcases hfib_even n with ⟨k, hk⟩
    have hdiff : Real.pi / Real.sqrt 5 * Real.goldenRatio ^ (3 * n) =
        Real.pi / Real.sqrt 5 * Real.goldenConj ^ (3 * n) + (k : ℤ) * (2 * Real.pi) := by
      have hb := Real.coe_fib_eq (3 * n)
      rw [hk] at hb
      push_cast at hb ⊢
      have hsq : Real.sqrt 5 ≠ 0 := by positivity
      field_simp at hb ⊢
      linarith
    rw [hdiff, Real.cos_add_int_mul_two_pi]
  simp_rw [hcos_eq]
  have hconj_lt : |Real.goldenConj| < 1 := by
    rw [Real.goldenConj, abs_lt]
    have h5l : (2 : ℝ) < Real.sqrt 5 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have h5u : Real.sqrt 5 < 3 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    constructor <;> linarith
  have hpow : Filter.Tendsto (fun n : ℕ => Real.goldenConj ^ (3 * n)) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun m : ℕ => Real.goldenConj ^ m) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_abs_lt_one hconj_lt
    exact h1.comp (Filter.tendsto_atTop_atTop_of_monotone (fun a b hab => by omega) (fun b => ⟨b, by omega⟩))
  have harg : Filter.Tendsto (fun n : ℕ => Real.pi / Real.sqrt 5 * Real.goldenConj ^ (3 * n))
      Filter.atTop (nhds 0) := by
    simpa using hpow.const_mul (Real.pi / Real.sqrt 5)
  have h := (Real.continuous_cos.tendsto 0).comp harg
  rw [Real.cos_zero] at h
  exact h
