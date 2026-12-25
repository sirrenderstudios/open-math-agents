import OMAStatements.S_mo_250339

private lemma sq_le_two_pow : ∀ i : ℕ, 4 ≤ i → i * i ≤ 2 ^ i := by
  intro i hi
  induction i with
  | zero => omega
  | succ n ih =>
    by_cases hn : n < 4
    · have : n = 3 := by omega
      subst this; norm_num
    · have hih := ih (by omega)
      have h2n : 2 * n + 1 ≤ n * n := by nlinarith
      calc (n + 1) * (n + 1) = n * n + (2 * n + 1) := by ring
        _ ≤ n * n + n * n := Nat.add_le_add_left h2n _
        _ = 2 * (n * n) := by ring
        _ ≤ 2 * 2 ^ n := Nat.mul_le_mul_left 2 hih
        _ = 2 ^ (n + 1) := by ring

theorem OMA.solution : type_of% @OMA.S_mo_250339.main := by
  intro a b ha hb
  have hbern : ∀ K : ℕ, 1 + (K : ℝ) * (b - 1) ≤ b ^ K := by
    intro K; induction K with
    | zero => simp
    | succ k ih =>
      push_cast
      have hsq : 0 ≤ (k : ℝ) * (b - 1) ^ 2 := by positivity
      have : (1 + (k : ℝ) * (b - 1)) * b ≤ b ^ k * b := mul_le_mul_of_nonneg_right ih (by linarith)
      rw [pow_succ]
      linarith
  obtain ⟨K, hK0⟩ := exists_nat_gt ((2 * a) / (b - 1))
  have hK : 2 * a < b ^ K := by
    have h1 : 2 * a < (K : ℝ) * (b - 1) := (div_lt_iff₀ (by linarith)).mp hK0
    linarith [hbern K]
  set M := max 4 K
  rw [← summable_nat_add_iff M]
  have hgeom : Summable (fun i : ℕ => ((1 / 2 : ℝ) ^ M) * (1 / 2 : ℝ) ^ i) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  refine Summable.of_nonneg_of_le (fun i => by positivity) (fun i => ?_) hgeom
  set n := i + M
  have hn4 : 4 ≤ n := le_trans (le_max_left 4 K) (Nat.le_add_left M i)
  have hnK : K ≤ n := le_trans (le_max_right 4 K) (Nat.le_add_left M i)
  have hexp : K * n ≤ 2 ^ n := le_trans (Nat.mul_le_mul_right n hnK) (sq_le_two_pow n hn4)
  have hb_inv_le : (1 / b) ^ (2 ^ n) ≤ (1 / b) ^ (K * n) :=
    pow_le_pow_of_le_one (by positivity) (by rw [div_le_one (by linarith)]; exact le_of_lt hb) hexp
  have ha_le : a / b ^ K ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  calc a ^ n * (1 / b) ^ (2 ^ n)
      ≤ a ^ n * (1 / b) ^ (K * n) := mul_le_mul_of_nonneg_left hb_inv_le (by positivity)
    _ = (a / b ^ K) ^ n := by rw [div_pow, one_pow, mul_one_div, pow_mul, ← div_pow]
    _ ≤ (1 / 2 : ℝ) ^ n := pow_le_pow_left₀ (by positivity) ha_le n
    _ = (1 / 2 : ℝ) ^ M * (1 / 2 : ℝ) ^ i := by rw [show n = M + i by omega, pow_add]
