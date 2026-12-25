import OMAStatements.S_mo_456764

private lemma dvd12 (a : ℤ) : (12 : ℤ) ∣ a ^ 2 * (a ^ 2 - 1) := by
  refine Int.dvd_of_emod_eq_zero ?_
  have h1 : (a ^ 2 * (a ^ 2 - 1)) % 12 = ((a % 12) ^ 2 * ((a % 12) ^ 2 - 1)) % 12 := by
    simp [pow_two, Int.mul_emod, Int.sub_emod]
  rw [h1]
  set r := a % 12
  have hlo : 0 ≤ r := Int.emod_nonneg a (by norm_num)
  have hhi : r < 12 := Int.emod_lt_of_pos a (by norm_num)
  interval_cases r <;> norm_num

private lemma dvd120 (a : ℤ) : (120 : ℤ) ∣ a ^ 3 * (a ^ 4 - 1) := by
  have h8 : (8 : ℤ) ∣ a ^ 3 * (a ^ 4 - 1) := by
    refine Int.dvd_of_emod_eq_zero ?_
    have h1 : (a ^ 3 * (a ^ 4 - 1)) % 8 = ((a % 8) ^ 3 * ((a % 8) ^ 4 - 1)) % 8 := by
      simp [pow_succ, Int.mul_emod, Int.sub_emod]
    rw [h1]
    set r := a % 8
    have hlo : 0 ≤ r := Int.emod_nonneg a (by norm_num)
    have hhi : r < 8 := Int.emod_lt_of_pos a (by norm_num)
    interval_cases r <;> norm_num
  have h3 : (3 : ℤ) ∣ a ^ 3 * (a ^ 4 - 1) := by
    refine Int.dvd_of_emod_eq_zero ?_
    have h1 : (a ^ 3 * (a ^ 4 - 1)) % 3 = ((a % 3) ^ 3 * ((a % 3) ^ 4 - 1)) % 3 := by
      simp [pow_succ, Int.mul_emod, Int.sub_emod]
    rw [h1]
    set r := a % 3
    have hlo : 0 ≤ r := Int.emod_nonneg a (by norm_num)
    have hhi : r < 3 := Int.emod_lt_of_pos a (by norm_num)
    interval_cases r <;> norm_num
  have h5 : (5 : ℤ) ∣ a ^ 3 * (a ^ 4 - 1) := by
    refine Int.dvd_of_emod_eq_zero ?_
    have h1 : (a ^ 3 * (a ^ 4 - 1)) % 5 = ((a % 5) ^ 3 * ((a % 5) ^ 4 - 1)) % 5 := by
      simp [pow_succ, Int.mul_emod, Int.sub_emod]
    rw [h1]
    set r := a % 5
    have hlo : 0 ≤ r := Int.emod_nonneg a (by norm_num)
    have hhi : r < 5 := Int.emod_lt_of_pos a (by norm_num)
    interval_cases r <;> norm_num
  omega

theorem OMA.solution : type_of% @OMA.S_mo_456764.main := by
  intro k hk1 hk2 a
  interval_cases k
  · rcases dvd12 a with ⟨m, hm⟩
    refine ⟨m, ?_⟩
    have hb2 : bernoulli 2 = (1 : ℚ) / 6 := by norm_num [bernoulli_eq_bernoulli'_of_ne_one, bernoulli'_two]
    rw [hb2]
    have hq : (a : ℚ) ^ 2 * ((a : ℚ) ^ 2 - 1) = 12 * (m : ℚ) := by exact_mod_cast hm
    linear_combination hq / 12
  · rcases dvd120 a with ⟨m, hm⟩
    refine ⟨-m, ?_⟩
    have hb4 : bernoulli 4 = -(1 : ℚ) / 30 := by norm_num [bernoulli_eq_bernoulli'_of_ne_one, bernoulli'_four]
    rw [hb4]
    have hq : (a : ℚ) ^ 3 * ((a : ℚ) ^ 4 - 1) = 120 * (m : ℚ) := by exact_mod_cast hm
    push_cast
    linear_combination -hq / 120
