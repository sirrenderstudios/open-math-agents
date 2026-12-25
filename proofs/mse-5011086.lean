import OMAStatements.S_mse_5011086

theorem OMA.solution : type_of% @OMA.S_mse_5011086.main := by
  have h4mod : ∀ m : ℕ, 4 ^ m % 3 = 1 := by
    intro m
    induction m with
    | zero => norm_num
    | succ m ih =>
      rw [pow_succ, Nat.mul_mod, ih]
  have h2odd : ∀ m : ℕ, 2 ^ (2 * m + 1) % 3 = 2 := by
    intro m
    have h : 2 ^ (2 * m + 1) = 4 ^ m * 2 := by
      rw [pow_succ, pow_mul]
      norm_num
    rw [h, Nat.mul_mod, h4mod m]
  intro n hn
  constructor
  · rintro ⟨k, hk⟩
    have hmod : 2 ^ k % 3 = 1 := by omega
    have heven : k % 2 = 0 := by
      by_contra hodd
      have h2 := h2odd (k / 2)
      have hk_eq : 2 * (k / 2) + 1 = k := by omega
      rw [hk_eq] at h2
      omega
    refine ⟨k / 2, ?_, ?_⟩
    · by_contra hj
      have hk2 : k ≤ 2 := by omega
      have h2k : 2 ^ k ≤ 4 := by
        interval_cases k <;> norm_num
      omega
    · have h4 : 4 ^ (k / 2) = 2 ^ k := by
        have hk2 : k = 2 * (k / 2) := by omega
        rw [hk2, pow_mul]
        norm_num
      omega
  · rintro ⟨j, hj, rfl⟩
    refine ⟨2 * j, ?_⟩
    have h4 : 2 ^ (2 * j) = 4 ^ j := by rw [pow_mul]; norm_num
    have hm := h4mod j
    have hpos : 1 ≤ 4 ^ j := Nat.one_le_pow j 4 (by norm_num)
    omega
