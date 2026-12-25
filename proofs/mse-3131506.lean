import OMAStatements.S_mse_3131506

theorem OMA.solution : type_of% @OMA.S_mse_3131506.main := by
  constructor
  · intro n a b ha hb hab
    have ha2 : 2 ≤ a := ha.two_le
    have hb2 : 2 ≤ b := hb.two_le
    rcases le_total a b with hle | hle
    · refine ⟨b, hb, by omega, by omega, ?_⟩
      intro hnp
      by_contra hnb
      have : b = n := by omega
      exact hnp (this ▸ hb)
    · refine ⟨a, ha, by omega, by omega, ?_⟩
      intro hnp
      by_contra hna
      have : a = n := by omega
      exact hnp (this ▸ ha)
  · intro n p q r hn hnp hpn hnr hrn hr hno
    have hqr : q ≤ r := by
      by_contra hgt
      push_neg at hgt
      exact hno r (by omega) hgt hr
    have h1 : q * n ^ 2 ≤ r * n ^ 2 := Nat.mul_le_mul_right (n ^ 2) hqr
    have h2 : r * n ^ 2 < (n + 2) ^ 2 * n ^ 2 :=
      Nat.mul_lt_mul_of_pos_right hrn (by positivity)
    have h3 : (n + 2) ^ 2 * n ^ 2 ≤ (n + 2) ^ 2 * p :=
      Nat.mul_le_mul_left ((n + 2) ^ 2) hnp
    linarith
