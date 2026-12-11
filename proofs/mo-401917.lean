-- Upstream: statements/mo-401917.lean (declaration OMA.S_mo_401917.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_401917
import Mathlib

open OMA.S_mo_401917

theorem OMA.solution : type_of% @OMA.S_mo_401917.main := by
  intro n a M φ Φ ha hM hφ hΦ
  have hs : ∀ X i, 0 < scale φ Φ X i := by
    intro X i; cases i <;> simp [scale, hφ, hΦ]
  constructor
  · intro h
    choose C hC0 hC using h
    refine ⟨∑ i, C i, Finset.sum_nonneg (fun i _ => hC0 i), fun X T => ?_⟩
    have hT : T = ∑ i, T i • (Pi.single i 1 : Phase n) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    have key : ∀ i, |T i / scale φ Φ X i| ≤ metricNorm φ Φ X T := fun i => by
      unfold metricNorm
      rw [← Real.sqrt_sq_eq_abs]
      apply Real.sqrt_le_sqrt
      exact Finset.single_le_sum (f := fun j => (T j / scale φ Φ X j) ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    calc ‖fderiv ℝ a X T‖ = ‖∑ i, T i • fderiv ℝ a X (Pi.single i 1)‖ := by
          conv_lhs => rw [hT]
          rw [map_sum]; simp only [map_smul]
      _ ≤ ∑ i, ‖T i • fderiv ℝ a X (Pi.single i 1)‖ := norm_sum_le _ _
      _ ≤ ∑ i, C i * (M X * metricNorm φ Φ X T) := by
          apply Finset.sum_le_sum; intro i _
          rw [norm_smul, Real.norm_eq_abs]
          have h2 := key i
          rw [abs_div, abs_of_pos (hs X i)] at h2
          calc |T i| * ‖fderiv ℝ a X (Pi.single i 1)‖
              ≤ |T i| * (C i * M X / scale φ Φ X i) :=
                mul_le_mul_of_nonneg_left (hC i X) (abs_nonneg _)
            _ = C i * M X * (|T i| / scale φ Φ X i) := by ring
            _ ≤ C i * M X * metricNorm φ Φ X T :=
                mul_le_mul_of_nonneg_left h2 (mul_nonneg (hC0 i) (hM X).le)
            _ = C i * (M X * metricNorm φ Φ X T) := by ring
      _ = (∑ i, C i) * M X * metricNorm φ Φ X T := by rw [← Finset.sum_mul]; ring
  · rintro ⟨C, hC0, hC⟩ i
    refine ⟨C, hC0, fun X => ?_⟩
    have hm : metricNorm φ Φ X (Pi.single i 1) = 1 / scale φ Φ X i := by
      unfold metricNorm
      rw [Finset.sum_eq_single i]
      · rw [Pi.single_eq_same, Real.sqrt_sq (one_div_pos.mpr (hs X i)).le]
      · intro j _ hj; rw [Pi.single_eq_of_ne hj]; simp
      · intro h; exact absurd (Finset.mem_univ i) h
    have := hC X (Pi.single i 1)
    rw [hm] at this
    calc _ ≤ C * M X * (1 / scale φ Φ X i) := this
      _ = C * M X / scale φ Φ X i := by ring
