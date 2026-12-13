import OMAStatements.S_mo_140287
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_140287.main := by
  intro h hsc hd h0 x hx
  have hc : ConvexOn ℝ Set.univ h := hsc.convexOn
  have nonneg : ∀ y : ℝ, 0 ≤ h y := by
    intro y
    rcases lt_trichotomy y 0 with hy | rfl | hy
    · have := hc.slope_le_of_hasDerivAt (Set.mem_univ y) (Set.mem_univ 0) hy hd
      rw [slope_def_field, h0] at this
      have hpos : 0 < 0 - y := by linarith
      rw [div_le_iff₀ hpos] at this
      linarith
    · exact h0.ge
    · have := hc.le_slope_of_hasDerivAt (Set.mem_univ 0) (Set.mem_univ y) hy hd
      rw [slope_def_field, h0] at this
      have hpos : 0 < y - 0 := by linarith
      rw [le_div_iff₀ hpos] at this
      linarith
  by_contra hneg
  have hx0 : h x = 0 := le_antisymm (not_lt.1 hneg) (nonneg x)
  have := hsc.2 (Set.mem_univ 0) (Set.mem_univ x) (Ne.symm hx)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul, h0, hx0, mul_zero, add_zero] at this
  exact absurd this (not_lt.2 (nonneg _))
