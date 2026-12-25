import OMAStatements.S_mse_4157573

theorem OMA.solution : type_of% @OMA.S_mse_4157573.main := by
  intro m p k hm hp
  have hm2 : m ^ 2 % 4 = 1 := by
    have h1 : m % 4 = 1 ∨ m % 4 = 3 := by omega
    rcases h1 with h1 | h1 <;>
    · rw [sq, Int.mul_emod, h1]; norm_num
  have hpk : p ^ k % 4 = 1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Int.mul_emod, ih, hp]
      norm_num
  have hsub : (m ^ 2 - p ^ k) % 4 = 0 := by
    rw [Int.sub_emod, hm2, hpk]
    norm_num
  exact ⟨hsub, by omega⟩
