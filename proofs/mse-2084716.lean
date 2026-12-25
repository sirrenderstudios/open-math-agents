import OMAStatements.S_mse_2084716

theorem OMA.solution : type_of% @OMA.S_mse_2084716.main := by
  intro n
  constructor
  · induction n with
    | zero =>
      norm_num [OMA.S_mse_2084716.aTerm]
    | succ n ih =>
      simp only [OMA.S_mse_2084716.aTerm, ih]
      have hf1 : ((n + 1).factorial : ℚ) = ((n : ℚ) + 1) * (n.factorial : ℚ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hf2 : ((2 * (n + 1)).factorial : ℚ) =
          (2 * (n : ℚ) + 2) * (2 * (n : ℚ) + 1) * ((2 * n).factorial : ℚ) := by
        have h2 : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
        rw [h2, Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
      have hf3 : ((3 * (n + 1) + 2).factorial : ℚ) =
          (3 * (n : ℚ) + 5) * (3 * (n : ℚ) + 4) * (3 * (n : ℚ) + 3) * ((3 * n + 2).factorial : ℚ) := by
        have h3 : 3 * (n + 1) + 2 = ((3 * n + 2) + 1) + 1 + 1 := by omega
        rw [h3, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
      rw [hf1, hf2, hf3]
      have hpos1 : ((3 * n + 2).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
      have hpos2 : (n : ℚ) + 4 / 3 ≠ 0 := by positivity
      have hpos3 : (n : ℚ) + 5 / 3 ≠ 0 := by positivity
      have hpos4 : 3 * (n : ℚ) + 5 ≠ 0 := by positivity
      have hpos5 : 3 * (n : ℚ) + 4 ≠ 0 := by positivity
      have hpos6 : 3 * (n : ℚ) + 3 ≠ 0 := by positivity
      field_simp
      ring
  · have hchoose : ∀ k : ℕ,
        (Nat.choose (3 * (k + 1)) (k + 1) : ℚ) * ((k + 1).factorial : ℚ) * ((2 * (k + 1)).factorial : ℚ) =
        ((3 * (k + 1)).factorial : ℚ) := by
      intro k
      have h := Nat.choose_mul_factorial_mul_factorial (show k + 1 ≤ 3 * (k + 1) by omega)
      have hsub : 3 * (k + 1) - (k + 1) = 2 * (k + 1) := by omega
      rw [hsub] at h
      exact_mod_cast h
    have hb_alt : ∀ k : ℕ,
        OMA.S_mse_2084716.bTerm k =
        3 * ((k + 1).factorial : ℚ) * ((2 * (k + 1)).factorial : ℚ) /
          (((k + 1 : ℕ) : ℚ) * ((3 * (k + 1)).factorial : ℚ)) := by
      intro k
      induction k with
      | zero =>
        norm_num [OMA.S_mse_2084716.bTerm]
      | succ k ih =>
        simp only [OMA.S_mse_2084716.bTerm, ih]
        have hf1 : ((k + 1 + 1).factorial : ℚ) = ((k : ℚ) + 2) * ((k + 1).factorial : ℚ) := by
          rw [Nat.factorial_succ]; push_cast; ring
        have hf2 : ((2 * (k + 1 + 1)).factorial : ℚ) =
            (2 * (k : ℚ) + 4) * (2 * (k : ℚ) + 3) * ((2 * (k + 1)).factorial : ℚ) := by
          have h2 : 2 * (k + 1 + 1) = (2 * (k + 1) + 1) + 1 := by omega
          rw [h2, Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
        have hf3 : ((3 * (k + 1 + 1)).factorial : ℚ) =
            (3 * (k : ℚ) + 6) * (3 * (k : ℚ) + 5) * (3 * (k : ℚ) + 4) * ((3 * (k + 1)).factorial : ℚ) := by
          have h3 : 3 * (k + 1 + 1) = ((3 * (k + 1)) + 1) + 1 + 1 := by omega
          rw [h3, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
        rw [hf1, hf2, hf3]
        have hpos1 : ((3 * (k + 1)).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
        have hpos2 : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
        have hpos3 : ((k + 1 + 1 : ℕ) : ℚ) ≠ 0 := by positivity
        have hpos4 : (k : ℚ) + 4 / 3 ≠ 0 := by positivity
        have hpos5 : (k : ℚ) + 5 / 3 ≠ 0 := by positivity
        have hpos6 : 3 * (k : ℚ) + 6 ≠ 0 := by positivity
        have hpos7 : 3 * (k : ℚ) + 5 ≠ 0 := by positivity
        have hpos8 : 3 * (k : ℚ) + 4 ≠ 0 := by positivity
        push_cast
        field_simp
        ring
    rw [hb_alt n]
    have hc := hchoose n
    have hpos1 : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have hpos2 : ((3 * (n + 1)).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    have hpos3 : (Nat.choose (3 * (n + 1)) (n + 1) : ℚ) ≠ 0 := by
      exact_mod_cast Nat.ne_of_gt (Nat.choose_pos (by omega))
    field_simp
    linear_combination hc
