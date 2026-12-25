import OMAStatements.S_mo_414796

private lemma nat_pow_lo : (2 * 23 * 9 * 109 * 1 : ℕ) ^ 177 < (23 ^ 5) ^ 121 := by
  decide +kernel

private lemma nat_pow_hi : (23 ^ 5 : ℕ) ^ 229 < (2 * 23 * 9 * 109 * 1) ^ 335 := by
  decide +kernel

theorem OMA.solution : type_of% @OMA.S_mo_414796.main := by
  set A : ℝ := Real.log ((23 : ℝ) ^ 5)
  set B : ℝ := Real.log (2 * 23 * 9 * 109 * 1)
  have hBpos : (0 : ℝ) < B := Real.log_pos (by norm_num)
  refine ⟨by norm_num, ?_, ?_⟩
  · rw [lt_div_iff₀ hBpos]
    have hpow : (2 * 23 * 9 * 109 * 1 : ℝ) ^ (177 : ℕ) < ((23 : ℝ) ^ 5) ^ (121 : ℕ) := by
      exact_mod_cast nat_pow_lo
    have hlog0 := Real.log_lt_log (by positivity) hpow
    have hlog : (177 : ℝ) * B < (121 : ℝ) * A := by
      rw [Real.log_pow, Real.log_pow] at hlog0
      simpa [A, B] using hlog0
    have hdec : (1.4628 : ℝ) = 14628 / 10000 := by norm_num
    rw [hdec]
    linarith
  · rw [div_lt_iff₀ hBpos]
    have hpow : ((23 : ℝ) ^ 5) ^ (229 : ℕ) < (2 * 23 * 9 * 109 * 1 : ℝ) ^ (335 : ℕ) := by
      exact_mod_cast nat_pow_hi
    have hlog0 := Real.log_lt_log (by positivity) hpow
    have hlog : (229 : ℝ) * A < (335 : ℝ) * B := by
      rw [Real.log_pow, Real.log_pow] at hlog0
      simpa [A, B] using hlog0
    have hdec : (1.4629 : ℝ) = 14629 / 10000 := by norm_num
    rw [hdec]
    linarith
