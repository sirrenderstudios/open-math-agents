import OMAStatements.S_mo_343816
import Mathlib

open OMA.S_mo_343816

theorem OMA.solution : type_of% @OMA.S_mo_343816.main := by
  have hmem : ∀ x y z : ℝ, ((x, y, z) : ℝ × ℝ × ℝ) ∈ solidCone ↔
      0 ≤ z ∧ z ≤ 1 - Real.sqrt (x ^ 2 + y ^ 2) := fun _ _ _ => Iff.rfl
  refine ⟨⟨(0, 0, 0), ?_⟩, ?_, ?_⟩
  · rw [hmem]
    simp
  · rintro ⟨x1, y1, z1⟩ h1 ⟨x2, y2, z2⟩ h2 a b ha hb hab
    rw [hmem] at h1 h2
    obtain ⟨h1a, h1b⟩ := h1
    obtain ⟨h2a, h2b⟩ := h2
    show ((a * x1 + b * x2, a * y1 + b * y2, a * z1 + b * z2) : ℝ × ℝ × ℝ) ∈ solidCone
    rw [hmem]
    refine ⟨by positivity, ?_⟩
    have hcs : x1 * x2 + y1 * y2 ≤
        Real.sqrt (x1 ^ 2 + y1 ^ 2) * Real.sqrt (x2 ^ 2 + y2 ^ 2) := by
      rw [← Real.sqrt_mul (by positivity)]
      exact (le_abs_self _).trans
        (Real.abs_le_sqrt (by nlinarith [sq_nonneg (x1 * y2 - y1 * x2)]))
    have hs1 : Real.sqrt (x1 ^ 2 + y1 ^ 2) ^ 2 = x1 ^ 2 + y1 ^ 2 := Real.sq_sqrt (by positivity)
    have hs2 : Real.sqrt (x2 ^ 2 + y2 ^ 2) ^ 2 = x2 ^ 2 + y2 ^ 2 := Real.sq_sqrt (by positivity)
    have e1 : a ^ 2 * Real.sqrt (x1 ^ 2 + y1 ^ 2) ^ 2 = a ^ 2 * (x1 ^ 2 + y1 ^ 2) := by rw [hs1]
    have e2 : b ^ 2 * Real.sqrt (x2 ^ 2 + y2 ^ 2) ^ 2 = b ^ 2 * (x2 ^ 2 + y2 ^ 2) := by rw [hs2]
    have e3 := mul_le_mul_of_nonneg_left hcs (mul_nonneg ha hb)
    have hs : Real.sqrt ((a * x1 + b * x2) ^ 2 + (a * y1 + b * y2) ^ 2) ≤
        a * Real.sqrt (x1 ^ 2 + y1 ^ 2) + b * Real.sqrt (x2 ^ 2 + y2 ^ 2) :=
      Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
    have e4 := mul_le_mul_of_nonneg_left h1b ha
    have e5 := mul_le_mul_of_nonneg_left h2b hb
    nlinarith
  · refine IsCompact.of_isClosed_subset
      (isCompact_Icc (a := ((-1, -1, 0) : ℝ × ℝ × ℝ)) (b := (1, 1, 1))) ?_ ?_
    · have hc : IsClosed ({p : ℝ × ℝ × ℝ | 0 ≤ p.2.2} ∩
          {p : ℝ × ℝ × ℝ | p.2.2 ≤ 1 - Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2)}) :=
        (isClosed_le continuous_const (by fun_prop)).inter
          (isClosed_le (by fun_prop) (by fun_prop))
      exact hc
    · rintro ⟨x, y, z⟩ h
      rw [hmem] at h
      obtain ⟨hz0, hz1⟩ := h
      have hsq := Real.sqrt_nonneg (x ^ 2 + y ^ 2)
      have h1 : Real.sqrt (x ^ 2 + y ^ 2) ≤ 1 := by linarith
      have h2 := (Real.sqrt_le_iff.1 h1).2
      have hx1 : x ≤ 1 := by nlinarith [sq_nonneg (x - 1), sq_nonneg y]
      have hx2 : -1 ≤ x := by nlinarith [sq_nonneg (x + 1), sq_nonneg y]
      have hy1 : y ≤ 1 := by nlinarith [sq_nonneg (y - 1), sq_nonneg x]
      have hy2 : -1 ≤ y := by nlinarith [sq_nonneg (y + 1), sq_nonneg x]
      exact ⟨Prod.mk_le_mk.2 ⟨hx2, Prod.mk_le_mk.2 ⟨hy2, hz0⟩⟩,
        Prod.mk_le_mk.2 ⟨hx1, Prod.mk_le_mk.2 ⟨hy1, by linarith⟩⟩⟩
