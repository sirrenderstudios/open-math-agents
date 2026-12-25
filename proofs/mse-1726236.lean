import OMAStatements.S_mse_1726236

theorem OMA.solution : type_of% @OMA.S_mse_1726236.main := by
  have hpos : ∀ n : ℕ, 0 < OMA.S_mse_1726236.product n := by
    intro n
    unfold OMA.S_mse_1726236.product
    apply Finset.prod_pos
    intro p _
    split_ifs with hp
    · have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp.two_le
      have hsub : (0 : ℚ) < 1 - 1 / (p : ℚ) := by
        rw [sub_pos, div_lt_one (by linarith)]
        linarith
      exact inv_pos.mpr hsub
    · norm_num
  refine ⟨hpos, ?_, ?_⟩
  · intro p hp
    have hpeq : p - 1 + 1 = p := Nat.sub_add_cancel hp.pos
    have hstep : OMA.S_mse_1726236.product p =
        OMA.S_mse_1726236.product (p - 1) * (1 - 1 / (p : ℚ))⁻¹ := by
      unfold OMA.S_mse_1726236.product
      conv_lhs => rw [← hpeq]
      rw [Finset.prod_range_succ, hpeq, if_pos hp]
    rw [hstep]
    have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp.two_le
    have hp0 : (p : ℚ) ≠ 0 := by linarith
    have hp1 : (p : ℚ) - 1 ≠ 0 := by linarith
    have hsub : (1 : ℚ) - 1 / (p : ℚ) ≠ 0 := by
      rw [sub_ne_zero]
      intro h
      have : (1 : ℚ) = (p : ℚ) := by field_simp at h; linarith
      linarith
    field_simp
    ring
  · intro n hn hnp
    have hneq : n - 1 + 1 = n := Nat.sub_add_cancel hn
    unfold OMA.S_mse_1726236.product
    conv_lhs => rw [← hneq]
    rw [Finset.prod_range_succ, hneq, if_neg hnp, mul_one]
