import OMAStatements.S_mo_332041
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_332041.main := by
  intro H _ _ p hp u v
  have hx : 0 ≤ ‖u‖ := norm_nonneg u
  have hy : 0 ≤ ‖v‖ := norm_nonneg v
  have ha : 0 ≤ ‖u‖ ^ (p - 2) := Real.rpow_nonneg hx _
  have hb : 0 ≤ ‖v‖ ^ (p - 2) := Real.rpow_nonneg hy _
  have hp2 : 0 ≤ p - 2 := by linarith
  have key : inner ℝ (‖u‖ ^ (p - 2) • u - ‖v‖ ^ (p - 2) • v) (u - v) =
      (‖u‖ ^ (p - 2) + ‖v‖ ^ (p - 2)) * (‖u‖ * ‖v‖ - inner ℝ u v) +
        (‖u‖ ^ (p - 2) * ‖u‖ - ‖v‖ ^ (p - 2) * ‖v‖) * (‖u‖ - ‖v‖) := by
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_self_eq_norm_sq]
    rw [real_inner_comm u v]
    ring
  have hcs : inner ℝ u v ≤ ‖u‖ * ‖v‖ := real_inner_le_norm u v
  have h1 : 0 ≤ (‖u‖ ^ (p - 2) * ‖u‖ - ‖v‖ ^ (p - 2) * ‖v‖) * (‖u‖ - ‖v‖) := by
    rcases le_total ‖u‖ ‖v‖ with h | h
    · have hab : ‖u‖ ^ (p - 2) ≤ ‖v‖ ^ (p - 2) := Real.rpow_le_rpow hx h hp2
      have h2 : ‖u‖ ^ (p - 2) * ‖u‖ ≤ ‖v‖ ^ (p - 2) * ‖v‖ := mul_le_mul hab h hx hb
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · have hab : ‖v‖ ^ (p - 2) ≤ ‖u‖ ^ (p - 2) := Real.rpow_le_rpow hy h hp2
      have h2 : ‖v‖ ^ (p - 2) * ‖v‖ ≤ ‖u‖ ^ (p - 2) * ‖u‖ := mul_le_mul hab h hy ha
      exact mul_nonneg (by linarith) (by linarith)
  have h0 : 0 ≤ (‖u‖ ^ (p - 2) + ‖v‖ ^ (p - 2)) * (‖u‖ * ‖v‖ - inner ℝ u v) :=
    mul_nonneg (add_nonneg ha hb) (by linarith)
  refine ⟨by rw [key]; exact add_nonneg h0 h1, ⟨fun hz => ?_, fun huv => by rw [huv]; simp⟩⟩
  rw [key] at hz
  have e1 : (‖u‖ ^ (p - 2) + ‖v‖ ^ (p - 2)) * (‖u‖ * ‖v‖ - inner ℝ u v) = 0 := by linarith
  have e2 : (‖u‖ ^ (p - 2) * ‖u‖ - ‖v‖ ^ (p - 2) * ‖v‖) * (‖u‖ - ‖v‖) = 0 := by linarith
  have hxy : ‖u‖ = ‖v‖ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have hy0 : 0 < ‖v‖ := lt_of_le_of_lt hx h
      have hb0 : 0 < ‖v‖ ^ (p - 2) := Real.rpow_pos_of_pos hy0 _
      have hab : ‖u‖ ^ (p - 2) ≤ ‖v‖ ^ (p - 2) := Real.rpow_le_rpow hx h.le hp2
      have h3 := mul_le_mul_of_nonneg_right hab hx
      have h4 := mul_lt_mul_of_pos_left h hb0
      have : 0 < (‖u‖ ^ (p - 2) * ‖u‖ - ‖v‖ ^ (p - 2) * ‖v‖) * (‖u‖ - ‖v‖) :=
        mul_pos_of_neg_of_neg (by linarith) (by linarith)
      linarith
    · have hx0 : 0 < ‖u‖ := lt_of_le_of_lt hy h
      have ha0 : 0 < ‖u‖ ^ (p - 2) := Real.rpow_pos_of_pos hx0 _
      have hab : ‖v‖ ^ (p - 2) ≤ ‖u‖ ^ (p - 2) := Real.rpow_le_rpow hy h.le hp2
      have h3 := mul_le_mul_of_nonneg_right hab hy
      have h4 := mul_lt_mul_of_pos_left h ha0
      have : 0 < (‖u‖ ^ (p - 2) * ‖u‖ - ‖v‖ ^ (p - 2) * ‖v‖) * (‖u‖ - ‖v‖) :=
        mul_pos (by linarith) (by linarith)
      linarith
  by_cases hx0 : ‖u‖ = 0
  · have hu : u = 0 := norm_eq_zero.1 hx0
    have hv : v = 0 := norm_eq_zero.1 (hxy ▸ hx0)
    rw [hu, hv]
  · have hxpos : 0 < ‖u‖ := lt_of_le_of_ne hx (Ne.symm hx0)
    have ha0 : 0 < ‖u‖ ^ (p - 2) := Real.rpow_pos_of_pos hxpos _
    have hinn : ‖u‖ * ‖v‖ - inner ℝ u v = 0 := by
      rcases mul_eq_zero.1 e1 with h | h
      · linarith
      · exact h
    have hn : ‖u - v‖ ^ 2 = 0 := by
      rw [@norm_sub_sq_real]
      rw [← hxy] at hinn ⊢
      nlinarith
    exact sub_eq_zero.1 (norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 hn))
