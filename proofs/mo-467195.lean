import OMAStatements.S_mo_467195

theorem OMA.solution : type_of% @OMA.S_mo_467195.main := by
  intro c x u hc0 hc1 hx0 hx1 hu0 hle hgt n
  induction n with
  | zero =>
    have hceil : ⌈x⌉ = 1 := Int.ceil_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
    simp [hu0, hceil]
  | succ n ih =>
    set y : ℝ := x - (n : ℝ) * c
    set k : ℤ := ⌈y⌉
    have hky : (k : ℝ) - 1 < y := by
      have := Int.ceil_lt_add_one y
      linarith
    have hyk : y ≤ (k : ℝ) := Int.le_ceil y
    have hyn : x - ((n + 1 : ℕ) : ℝ) * c = y - c := by push_cast; ring
    rw [hyn]
    by_cases h : u n ≤ c
    · rw [hle n h, ih]
      have hceil : ⌈y - c⌉ = k - 1 := by
        apply Int.ceil_eq_iff.mpr
        push_cast
        constructor <;> linarith
      rw [hceil]
      push_cast
      ring
    · push_neg at h
      rw [hgt n h, ih]
      have hceil : ⌈y - c⌉ = k := by
        apply Int.ceil_eq_iff.mpr
        constructor <;> linarith
      rw [hceil]
      ring
