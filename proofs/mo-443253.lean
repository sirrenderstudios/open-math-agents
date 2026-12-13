import OMAStatements.S_mo_443253
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_443253.main := by
  intro n
  have hnn : ∀ ξ : Fin n → ℝ, 0 ≤ dotProduct ξ ξ := fun ξ =>
    Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hinj : ∀ (A : Matrix (Fin n) (Fin n) ℝ) (c : ℝ), 0 < c →
      (∀ ξ : Fin n → ℝ, c * dotProduct ξ ξ ≤ dotProduct ξ (A.mulVec ξ)) →
      Function.Injective A.mulVec := by
    intro A c hc h ξ η he
    have h0 : A.mulVec (ξ - η) = 0 := by rw [Matrix.mulVec_sub, he, sub_self]
    have h1 := h (ξ - η)
    rw [h0, dotProduct_zero] at h1
    have h2 : dotProduct (ξ - η) (ξ - η) = 0 :=
      le_antisymm (by nlinarith [hnn (ξ - η)]) (hnn _)
    exact sub_eq_zero.1 (dotProduct_self_eq_zero.1 h2)
  have hunit : ∀ (A : Matrix (Fin n) (Fin n) ℝ) (c : ℝ), 0 < c →
      (∀ ξ : Fin n → ℝ, c * dotProduct ξ ξ ≤ dotProduct ξ (A.mulVec ξ)) → IsUnit A.det :=
    fun A c hc h =>
      (Matrix.isUnit_iff_isUnit_det A).1 (Matrix.mulVec_injective_iff_isUnit.1 (hinj A c hc h))
  intro A c hc h
  refine ⟨hinj A c hc h, hunit A c hc h, fun ξ => ?_, fun B M δ hB hδ hlt => ?_⟩
  · have hcs : dotProduct ξ (A.mulVec ξ) ≤
        Real.sqrt (dotProduct ξ ξ) * Real.sqrt (dotProduct (A.mulVec ξ) (A.mulVec ξ)) := by
      rw [← Real.sqrt_mul (hnn ξ)]
      have hsq := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ ξ (A.mulVec ξ)
      have e1 : ∀ v : Fin n → ℝ, dotProduct v v = ∑ i, v i ^ 2 := fun v => by
        simp [dotProduct, pow_two]
      rw [e1 ξ, e1 (A.mulVec ξ)]
      exact (le_abs_self _).trans (Real.abs_le_sqrt hsq)
    rcases eq_or_lt_of_le (Real.sqrt_nonneg (dotProduct ξ ξ)) with h0 | hpos
    · rw [← h0, mul_zero]; exact Real.sqrt_nonneg _
    · have h1 := h ξ
      have h3 : Real.sqrt (dotProduct ξ ξ) * (c * Real.sqrt (dotProduct ξ ξ)) ≤
          Real.sqrt (dotProduct ξ ξ) * Real.sqrt (dotProduct (A.mulVec ξ) (A.mulVec ξ)) := by
        have e : Real.sqrt (dotProduct ξ ξ) * (c * Real.sqrt (dotProduct ξ ξ)) =
            c * (Real.sqrt (dotProduct ξ ξ) * Real.sqrt (dotProduct ξ ξ)) := by ring
        rw [e, Real.mul_self_sqrt (hnn ξ)]
        exact h1.trans hcs
      exact le_of_mul_le_mul_left h3 hpos
  · have hk : ∀ ξ : Fin n → ℝ,
        (c - δ * M) * dotProduct ξ ξ ≤ dotProduct ξ ((A + δ • B).mulVec ξ) := by
      intro ξ
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
      have h1 := h ξ
      have h2 := (abs_le.1 (hB ξ)).1
      nlinarith [mul_le_mul_of_nonneg_left h2 hδ]
    exact ⟨hk, hunit _ _ (by linarith) hk⟩
