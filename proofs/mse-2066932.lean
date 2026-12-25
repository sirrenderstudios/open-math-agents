import OMAStatements.S_mse_2066932

theorem OMA.solution : type_of% @OMA.S_mse_2066932.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hspos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have h1s : (1 : ℝ) + Real.sqrt 2 ≠ 0 := by linarith
    have hs0 : Real.sqrt 2 ≠ 0 := ne_of_gt hspos
    constructor
    · field_simp [h1s]
      have hs4 : Real.sqrt 2 ^ 4 = 4 := by nlinarith
      have hs6 : Real.sqrt 2 ^ 6 = 8 := by nlinarith
      have hs8 : Real.sqrt 2 ^ 8 = 16 := by nlinarith
      have hs3 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by nlinarith
      have hs5 : Real.sqrt 2 ^ 5 = 4 * Real.sqrt 2 := by nlinarith
      have hs7 : Real.sqrt 2 ^ 7 = 8 * Real.sqrt 2 := by nlinarith
      nlinarith
    · field_simp [hs0]
      nlinarith
  · have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith
  · have h7 : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
    nlinarith
  · have h11a : Real.sqrt (Real.sqrt 11) ^ 2 = Real.sqrt 11 :=
      Real.sq_sqrt (Real.sqrt_nonneg 11)
    have h11b : Real.sqrt 11 ^ 2 = 11 := Real.sq_sqrt (by norm_num)
    have h11c : Real.sqrt (Real.sqrt 11) ^ 4 = 11 := by nlinarith
    nlinarith
