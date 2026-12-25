import OMAStatements.S_mse_4655227

theorem OMA.solution : type_of% @OMA.S_mse_4655227.main := by
  have hlow : Real.pi / 3 < Real.arccos (1 / 3) := by
    rw [← Real.arccos_cos (by positivity : (0 : ℝ) ≤ Real.pi / 3) (by linarith [Real.pi_pos])]
    rw [Real.cos_pi_div_three]
    exact Real.arccos_lt_arccos (by norm_num) (by norm_num) (by norm_num)
  have hhigh : Real.arccos (1 / 3) < 2 * Real.pi / 5 := by
    rw [← Real.arccos_cos (by positivity : (0 : ℝ) ≤ 2 * Real.pi / 5) (by linarith [Real.pi_pos])]
    have hcos : Real.cos (2 * Real.pi / 5) = (Real.sqrt 5 - 1) / 4 := by
      have h2 : 2 * Real.pi / 5 = 2 * (Real.pi / 5) := by ring
      rw [h2, Real.cos_two_mul, Real.cos_pi_div_five]
      have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      nlinarith
    have hlt : Real.cos (2 * Real.pi / 5) < 1 / 3 := by
      rw [hcos]
      have h5 : Real.sqrt 5 < 7 / 3 := by
        rw [Real.sqrt_lt' (by norm_num)]
        norm_num
      linarith
    exact Real.arccos_lt_arccos (by linarith [Real.neg_one_le_cos (2 * Real.pi / 5)]) hlt (by norm_num)
  refine ⟨hlow, hhigh, ?_⟩
  intro n hn
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp only [Nat.cast_zero, zero_mul] at hn
    linarith
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
  have h1 : (5 : ℝ) < (n : ℝ) := by
    have : (n : ℝ) * (2 * Real.pi / 5) > 2 * Real.pi := by nlinarith
    nlinarith
  have h2 : (n : ℝ) < 6 := by
    have : (n : ℝ) * (Real.pi / 3) < 2 * Real.pi := by nlinarith
    nlinarith
  have hn1 : 5 < n := by exact_mod_cast h1
  have hn2 : n < 6 := by exact_mod_cast h2
  omega
