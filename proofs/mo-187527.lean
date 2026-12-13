-- Upstream: statements/mo-187527.lean (declaration OMA.S_mo_187527.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_187527
import Mathlib

open OMA.S_mo_187527

theorem OMA.solution : type_of% @OMA.S_mo_187527.main := by
  intro E _ _ φ h1 h2
  have nrm : ∀ (n : ℤ) (ξ : E), ‖((2:ℝ)^n) • ξ‖ = (2:ℝ)^n * ‖ξ‖ := fun n ξ => by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  have hz : ∀ (j : ℕ) (ξ : E), (‖ξ‖ ≤ (2 : ℝ) ^ j ∨ (2 : ℝ) ^ (j + 2) ≤ ‖ξ‖) →
      dyadicPiece φ (j + 1) ξ = 0 := by
    intro j ξ h
    have p1 : (2:ℝ)^(-(j+1:ℤ)) = ((2:ℝ)^j * 2)⁻¹ := by rw [zpow_neg, ← pow_succ]; norm_cast
    have p0 : (2:ℝ)^(-(j:ℤ)) = ((2:ℝ)^j)⁻¹ := by rw [zpow_neg, zpow_natCast]
    have hj : (0:ℝ) < 2^j := by positivity
    simp only [dyadicPiece]
    rcases h with h | h
    · have A : ‖((2:ℝ)^(-(j+1:ℤ))) • ξ‖ ≤ 1 := by
        rw [nrm, p1, inv_mul_le_iff₀ (by positivity)]; linarith
      have B : ‖((2:ℝ)^(-(j:ℤ))) • ξ‖ ≤ 1 := by rw [nrm, p0, inv_mul_le_iff₀ hj]; linarith
      rw [h1 _ A, h1 _ B, sub_self]
    · have hp : (2:ℝ)^(j+2) = 2^j*4 := by rw [pow_add]; norm_num
      rw [hp] at h
      have A : 2 ≤ ‖((2:ℝ)^(-(j+1:ℤ))) • ξ‖ := by
        rw [nrm, p1, le_inv_mul_iff₀ (by positivity)]; linarith
      have B : 2 ≤ ‖((2:ℝ)^(-(j:ℤ))) • ξ‖ := by rw [nrm, p0, le_inv_mul_iff₀ hj]; linarith
      rw [h2 _ A, h2 _ B, sub_self]
  have tele : ∀ (N : ℕ) (ξ : E), ∑ k ∈ Finset.range (N + 1), dyadicPiece φ k ξ =
      φ (((2 : ℝ) ^ (-(N : ℤ))) • ξ) := by
    intro N ξ
    induction N with
    | zero => simp [dyadicPiece]
    | succ N ih => rw [Finset.sum_range_succ, ih]; simp only [dyadicPiece]; push_cast; ring
  refine ⟨hz, tele, fun ξ => ?_⟩
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt ‖ξ‖ (one_lt_two : (1:ℝ) < 2)
  have hs : HasSum (fun k => dyadicPiece φ k ξ) 1 := by
    have : HasSum (fun k => dyadicPiece φ k ξ)
        (∑ b ∈ Finset.range (K + 1), dyadicPiece φ b ξ) := hasSum_sum_of_ne_finset_zero ?_
    · rw [tele] at this
      rwa [h1] at this
      rw [nrm, zpow_neg, zpow_natCast, inv_mul_le_iff₀ (by positivity), mul_one]; exact hK.le
    · intro b hb
      simp only [Finset.mem_range, not_lt] at hb
      obtain ⟨j, rfl⟩ : ∃ j, b = j + 1 := ⟨b - 1, by omega⟩
      exact hz j ξ (Or.inl (hK.le.trans (pow_le_pow_right₀ one_le_two (by omega))))
  exact ⟨hs, hs.tsum_eq⟩
