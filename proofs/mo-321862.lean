import OMAStatements.S_mo_321862

theorem OMA.solution : type_of% @OMA.S_mo_321862.main := by
  constructor
  · decide +kernel
  · intro a ha b hb hab
    simp only [Set.mem_Icc] at ha hb
    dsimp only at hab
    have ha1 : a ≤ a ^ 2 := by nlinarith
    have hb1 : b ≤ b ^ 2 := by nlinarith
    have h0 : a ^ 2 - a = b ^ 2 - b := by omega
    have h1 : ((a ^ 2 - a : ℕ) : ℤ) = ((b ^ 2 - b : ℕ) : ℤ) := congr_arg Nat.cast h0
    rw [Nat.cast_sub ha1, Nat.cast_sub hb1, Nat.cast_pow, Nat.cast_pow] at h1
    have h2 : ((a : ℤ) - b) * (a + b - 1) = 0 := by linarith
    rcases mul_eq_zero.mp h2 with h | h <;> omega
