-- Upstream: statements/mo-426670.lean (declaration OMA.S_mo_426670.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_426670
import Mathlib

open OMA.S_mo_426670

open Matrix Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_426670.main := by
  intro m n k A S U V B _ P q hq0 hq1 hrow y x hx z hz C hC0 hC
  have hPres : P *ᵥ (y - A *ᵥ x) = 0 := by
    show (diagonal _ * ((1 - B) * Aᵀ)) *ᵥ (y - A *ᵥ x) = 0
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero,
      Matrix.mulVec_zero]
  have hstep : ∀ r, z (r + 1) - x = (1 - P * A : Mat n n) *ᵥ (z r - x) := by
    intro r
    rw [hz r]
    have e1 : y - A *ᵥ z r = (y - A *ᵥ x) - A *ᵥ (z r - x) := by
      rw [Matrix.mulVec_sub]; abel
    rw [e1, Matrix.mulVec_sub, hPres, Matrix.sub_mulVec, Matrix.one_mulVec,
      ← Matrix.mulVec_mulVec]
    abel
  have hbound : ∀ (e : Fin n → ℝ) (K : ℝ), (∀ i, |e i| ≤ K) →
      ∀ i, |((1 - P * A : Mat n n) *ᵥ e) i| ≤ q * K := by
    intro e K he i
    have hK : 0 ≤ K := by
      by_cases hn : Nonempty (Fin n)
      · obtain ⟨j⟩ := hn; exact (abs_nonneg _).trans (he j)
      · exact absurd ⟨i⟩ hn
    simp only [Matrix.mulVec, dotProduct]
    calc |∑ j, (1 - P * A : Mat n n) i j * e j| ≤ ∑ j, |(1 - P * A : Mat n n) i j * e j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, |(1 - P * A : Mat n n) i j| * K := by
          apply Finset.sum_le_sum
          intro j _
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (he j) (abs_nonneg _)
      _ = (∑ j, |(1 - P * A : Mat n n) i j|) * K := by rw [Finset.sum_mul]
      _ ≤ q * K := mul_le_mul_of_nonneg_right (hrow i) hK
  have hmain : ∀ r i, |z r i - x i| ≤ q ^ r * C := by
    intro r
    induction r with
    | zero => intro i; simpa using hC i
    | succ r ih =>
      intro i
      have h := hbound (z r - x) (q ^ r * C) (fun j => by simpa using ih j) i
      rw [← hstep r] at h
      simpa [pow_succ, mul_comm, mul_left_comm, mul_assoc] using h
  refine ⟨hmain, ?_⟩
  rw [tendsto_pi_nhds]
  intro i
  have hq : Tendsto (fun r : ℕ => q ^ r * C) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const C
    simpa using this
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun r => norm_nonneg _) (fun r => by
    rw [Real.norm_eq_abs]; exact hmain r i) hq
