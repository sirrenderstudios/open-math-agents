import OMAStatements.S_mse_3268475

theorem OMA.solution : type_of% @OMA.S_mse_3268475.main := by
  have heq : ∀ (exponents : List ℕ) (n m : ℕ), OMA.S_mse_3268475.follows exponents n m →
      2 ^ exponents.sum * m = 3 ^ exponents.length * n + OMA.S_mse_3268475.correction exponents := by
    intro exponents
    induction exponents with
    | nil =>
      intro n m h
      simp [OMA.S_mse_3268475.follows, OMA.S_mse_3268475.correction] at h ⊢
      omega
    | cons e es ih =>
      intro n m h
      rcases h with ⟨n', hn', hrest⟩
      have hih := ih n' m hrest
      simp only [List.sum_cons, List.length_cons, OMA.S_mse_3268475.correction, pow_add, pow_succ]
      calc 2 ^ e * 2 ^ es.sum * m
          = 2 ^ e * (2 ^ es.sum * m) := by ring
        _ = 2 ^ e * (3 ^ es.length * n' + OMA.S_mse_3268475.correction es) := by rw [hih]
        _ = 3 ^ es.length * (2 ^ e * n') + 2 ^ e * OMA.S_mse_3268475.correction es := by ring
        _ = 3 ^ es.length * (3 * n + 1) + 2 ^ e * OMA.S_mse_3268475.correction es := by rw [hn']
        _ = 3 ^ es.length * 3 * n + (3 ^ es.length + 2 ^ e * OMA.S_mse_3268475.correction es) := by ring
  intro exponents n m h
  have h1 := heq exponents n m h
  refine ⟨h1, ?_⟩
  rw [h1, Nat.ModEq, Nat.mul_add_mod_self_right]
