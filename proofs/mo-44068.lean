import OMAStatements.S_mo_44068

theorem OMA.solution : type_of% @OMA.S_mo_44068.main := by
  dsimp only
  set M : Matrix (Fin 2) (Fin 2) ℕ := !![1, 1; 1, 0]
  have hM2 : M ^ 2 = M + 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M, pow_two, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨by simp [M], ?_, ?_⟩
  · rw [hM2]; simp [M]
  · intro n _
    have hpow : M ^ (n + 2) = M ^ (n + 1) + M ^ n := by
      calc M ^ (n + 2) = M ^ n * M ^ 2 := by rw [pow_add]
        _ = M ^ n * (M + 1) := by rw [hM2]
        _ = M ^ n * M + M ^ n * 1 := by rw [mul_add]
        _ = M ^ (n + 1) + M ^ n := by rw [← pow_succ, mul_one]
    rw [hpow]
    rfl
