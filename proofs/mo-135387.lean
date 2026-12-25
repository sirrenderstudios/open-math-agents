import OMAStatements.S_mo_135387

theorem OMA.solution : type_of% @OMA.S_mo_135387.main := by
  intro U V hU hV
  subst hU; subst hV
  have hUV : (!![1, 2; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ) * !![1, 0; 2, 1] = !![5, 2; 2, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  refine ⟨hUV, ?_⟩
  rw [hUV]
  intro k hk hnil
  set M : Matrix (Fin 2) (Fin 2) ℂ := !![5, 2; 2, 1]
  set r : ℝ := Real.sqrt 2
  have hr2 : (r : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  set lam : ℂ := ((3 + 2 * r : ℝ) : ℂ)
  set v : Fin 2 → ℂ := ![1 + (r : ℂ), 1]
  have hMv : M.mulVec v = lam • v := by
    ext i
    fin_cases i
    · simp [M, v, lam, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      linear_combination -2 * hr2
    · simp [M, v, lam, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
  have hMpow : ∀ m : ℕ, (M ^ m).mulVec v = (lam ^ m) • v := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hMv, smul_smul, pow_succ]
  have hsub : (M ^ k - 1).mulVec v = (lam ^ k - 1) • v := by
    rw [Matrix.sub_mulVec, hMpow k, Matrix.one_mulVec, sub_smul, one_smul]
  have hsubpow : ∀ m : ℕ, ((M ^ k - 1) ^ m).mulVec v = ((lam ^ k - 1) ^ m) • v := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hsub, smul_smul, pow_succ]
  rcases hnil with ⟨m, hm⟩
  have h0 : ((lam ^ k - 1) ^ m) • v = 0 := by
    rw [← hsubpow m, hm, Matrix.zero_mulVec]
  have h1 : (lam ^ k - 1) ^ m = 0 := by
    have := congr_fun h0 1
    simpa [v] using this
  have h2 : lam ^ k = 1 := sub_eq_zero.mp (eq_zero_of_pow_eq_zero h1)
  have hgt : (1 : ℝ) < (3 + 2 * r) ^ k := by
    have hbase : (1 : ℝ) < 3 + 2 * r := by
      have : 0 ≤ r := Real.sqrt_nonneg 2
      linarith
    exact one_lt_pow₀ hbase (Nat.ne_of_gt hk)
  have h2r : (3 + 2 * r) ^ k = 1 := by
    have : (((3 + 2 * r) ^ k : ℝ) : ℂ) = (1 : ℂ) := by
      simpa [lam] using h2
    exact_mod_cast this
  linarith
