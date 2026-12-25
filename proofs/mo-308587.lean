import OMAStatements.S_mo_308587

theorem OMA.solution : type_of% @OMA.S_mo_308587.main := by
  intro n A S L hlt hge m hm hmn
  have hSm : S m < A * L m := hlt m hm hmn
  refine ⟨by linarith, ?_⟩
  have hm_gt : (10 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 10 < m)
  have he_lt : Real.exp 1 < (m : ℝ) := lt_trans (lt_trans Real.exp_one_lt_d9 (by norm_num)) hm_gt
  have hlogm_gt1 : (1 : ℝ) < Real.log (m : ℝ) := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) he_lt
  have hLm_pos : 0 < L m := Real.log_pos hlogm_gt1
  have hSm_nonneg : 0 ≤ S m := by
    dsimp only [S]
    apply div_nonneg
    · exact Finset.sum_nonneg fun d _ => Nat.cast_nonneg d
    · exact Nat.cast_nonneg m
  have hA_pos : 0 < A := by nlinarith
  have hlog_lt : Real.log (m : ℝ) < Real.log (n : ℝ) :=
    Real.log_lt_log (by positivity) (by exact_mod_cast hmn)
  have hL_lt : L m < L n :=
    Real.log_lt_log (by linarith) hlog_lt
  nlinarith
