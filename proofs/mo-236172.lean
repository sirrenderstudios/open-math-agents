import OMAStatements.S_mo_236172

-- Upstream: statements/mo-236172.lean (declaration OMA.S_mo_236172.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_236172.main := by
  rintro ⟨C, hC⟩
  set K := C 1
  set m : ℝ := K ^ 2 + 2 with hm
  have mpos : 2 ≤ m := by nlinarith [sq_nonneg K]
  set t : ℝ := 1 / m
  have t0 : 0 < t := by positivity
  have t1 : t ≤ 1 / 2 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  set a : ℝ := (1 - t ^ 2) / (1 + t ^ 2)
  set b : ℝ := 2 * t / (1 + t ^ 2)
  have a0 : 0 < a := by apply div_pos <;> nlinarith
  have b0 : 0 < b := by positivity
  have hab : a ^ 2 + b ^ 2 = 1 := by
    simp only [a, b]; field_simp; ring
  have h := hC a b a0 b0
  rw [hab, Real.sqrt_one] at h
  have hK : K * Real.sqrt (a * b) ≤ Real.sqrt (K ^ 2 * (a * b)) := by
    rw [Real.sqrt_mul (sq_nonneg K), Real.sqrt_sq_eq_abs]
    exact mul_le_mul_of_nonneg_right (le_abs_self K) (Real.sqrt_nonneg _)
  have h3 := (Real.sqrt_le_sqrt_iff (by positivity)).mp (h.trans hK)
  -- 2(a+b) ≤ K^2 a b
  have ha1 : a ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith
  have key : 2 * a > (K ^ 2 - 2) * b := by
    simp only [a, b]
    rw [gt_iff_lt, ← sub_pos]
    have : 2 * ((1 - t ^ 2) / (1 + t ^ 2)) - (K ^ 2 - 2) * (2 * t / (1 + t ^ 2))
        = 2 * (1 - t ^ 2 - (K ^ 2 - 2) * t) / (1 + t ^ 2) := by field_simp
    rw [this]
    apply div_pos _ (by positivity)
    have ht : t * m = 1 := by simp only [t]; field_simp
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left ha1 (le_of_lt b0), sq_nonneg K, mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (le_of_lt b0) ha1) (sq_nonneg K)]
