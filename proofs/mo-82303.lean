-- Upstream: statements/mo-82303.lean (declaration OMA.S_mo_82303.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_82303
import Mathlib

open OMA.S_mo_82303

namespace OMA.H_mo_82303

open Matrix

theorem cs_nonneg (T : Mat) (j : Fin 4) : 0 ≤ columnSum T j :=
  Finset.sum_nonneg (fun _ _ => norm_nonneg _)

theorem cs_pos (T : Mat) (hT : T.det ≠ 0) (j : Fin 4) : 0 < columnSum T j := by
  rcases (cs_nonneg T j).lt_or_eq with h | h
  · exact h
  · exfalso
    apply hT
    apply Matrix.det_eq_zero_of_column_eq_zero j
    intro i
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => norm_nonneg (T i j))).mp h.symm i
      (Finset.mem_univ _)
    exact norm_eq_zero.mp this

theorem csC_ne (T : Mat) (hT : T.det ≠ 0) (j : Fin 4) : (columnSum T j : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (cs_pos T hT j).ne'

theorem B_mul (T : Mat) (hT : T.det ≠ 0) (v : Vec) :
    balanced T * diagonal (factors T v) = T * diagonal v := by
  unfold balanced factors
  rw [Matrix.mul_assoc, diagonal_mul_diagonal]
  congr 2
  funext j
  have := csC_ne T hT j
  field_simp

theorem colsum_B (T : Mat) (hT : T.det ≠ 0) (j : Fin 4) : columnSum (balanced T) j = 1 := by
  unfold balanced
  have hp := cs_pos T hT j
  have : columnSum (T * diagonal fun j => (columnSum T j : ℂ)⁻¹) j =
      (∑ i, ‖T i j‖) * (columnSum T j)⁻¹ := by
    unfold columnSum
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_diagonal, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Finset.sum_nonneg (fun i _ => norm_nonneg (T i j)))]
  rw [this]
  exact mul_inv_cancel₀ hp.ne'

theorem main_ineq (B : Mat) (hB : B.det ≠ 0) (hcol : ∀ j, columnSum B j = 1) (e : Vec)
    (he : ∀ j, e j ≠ 0) : condition B ≤ condition (B * diagonal e) := by
  set M := B * diagonal e with hM
  have hnB : normOne B = 1 := by
    apply le_antisymm
    · exact Finset.sup'_le _ _ (fun j _ => (hcol j).le)
    · rw [← hcol 0]; exact Finset.le_sup' (columnSum B) (Finset.mem_univ 0)
  have hBinv : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul B (isUnit_iff_ne_zero.mpr hB)
  have hMinv : M⁻¹ = diagonal (fun j => (e j)⁻¹) * B⁻¹ := by
    apply Matrix.inv_eq_left_inv
    rw [hM, Matrix.mul_assoc, ← Matrix.mul_assoc B⁻¹, hBinv, Matrix.one_mul,
      diagonal_mul_diagonal]
    rw [← diagonal_one]
    congr 1
    funext j
    exact inv_mul_cancel₀ (he j)
  have hcolM : ∀ j, columnSum M j = ‖e j‖ := by
    intro j
    have : columnSum M j = (∑ i, ‖B i j‖) * ‖e j‖ := by
      unfold columnSum
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [hM, mul_diagonal, norm_mul]
    rw [this]
    have h1 := hcol j
    unfold columnSum at h1
    rw [h1, one_mul]
  have heE : ∀ j, ‖e j‖ ≤ normOne M := by
    intro j
    rw [← hcolM j]
    exact Finset.le_sup' (columnSum M) (Finset.mem_univ j)
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (columnSum B⁻¹)
  unfold condition
  rw [hnB, one_mul]
  change normOne B⁻¹ ≤ normOne M * normOne M⁻¹
  unfold normOne at *
  rw [hk]
  have hepos : ∀ j, 0 < ‖e j‖ := fun j => norm_pos_iff.mpr (he j)
  calc columnSum B⁻¹ k = ∑ j, ‖B⁻¹ j k‖ := rfl
    _ ≤ ∑ j, (‖B⁻¹ j k‖ / ‖e j‖) * (Finset.univ.sup' Finset.univ_nonempty (columnSum M)) := by
        apply Finset.sum_le_sum
        intro j _
        rw [div_mul_eq_mul_div, le_div_iff₀ (hepos j)]
        exact mul_le_mul_of_nonneg_left (heE j) (norm_nonneg _)
    _ = (∑ j, ‖B⁻¹ j k‖ / ‖e j‖) * (Finset.univ.sup' Finset.univ_nonempty (columnSum M)) := by
        rw [Finset.sum_mul]
    _ = columnSum M⁻¹ k * (Finset.univ.sup' Finset.univ_nonempty (columnSum M)) := by
        congr 1
        simp only [columnSum, hMinv, diagonal_mul, norm_mul, norm_inv]
        apply Finset.sum_congr rfl
        intro j _
        ring
    _ ≤ (Finset.univ.sup' Finset.univ_nonempty (columnSum M)) *
          (Finset.univ.sup' Finset.univ_nonempty (columnSum M⁻¹)) := by
        rw [mul_comm]
        apply mul_le_mul_of_nonneg_left (Finset.le_sup' _ (Finset.mem_univ k))
        exact le_trans (norm_nonneg (e 0)) (heE 0)

end OMA.H_mo_82303

open Matrix OMA.H_mo_82303 in
theorem OMA.solution : type_of% @OMA.S_mo_82303.main := by
  intro T Jx Jy Hx Hy v A B d
  have hdetA : A.det = T.det * ∏ j, v j := by
    simp only [A, det_mul, det_diagonal]
  refine ⟨?_, ?_, ?_⟩
  · rw [hdetA, mul_eq_zero, Finset.prod_eq_zero_iff]
    simp
  · intro h u
    rw [det_mul, h, zero_mul]
  · intro hA
    rw [hdetA] at hA
    have hT : T.det ≠ 0 := left_ne_zero_of_mul hA
    have hv : ∀ j, v j ≠ 0 := by
      intro j hj
      exact right_ne_zero_of_mul hA (Finset.prod_eq_zero (Finset.mem_univ j) hj)
    have hd : ∀ j, d j ≠ 0 := fun j => mul_ne_zero (csC_ne T hT j) (hv j)
    have hBd : B * diagonal d = A := B_mul T hT v
    have hAd : A * diagonal (fun j => (d j)⁻¹) = B := by
      rw [← hBd, Matrix.mul_assoc, diagonal_mul_diagonal]
      have : (fun j => d j * (d j)⁻¹) = fun _ => (1 : ℂ) := by
        funext j; exact mul_inv_cancel₀ (hd j)
      rw [this, diagonal_one, Matrix.mul_one]
    have hBdet : B.det ≠ 0 := by
      simp only [B, balanced, det_mul, det_diagonal]
      refine mul_ne_zero hT ?_
      rw [Finset.prod_ne_zero_iff]
      intro j _
      exact inv_ne_zero (csC_ne T hT j)
    refine ⟨hd, colsum_B T hT, hBdet, ?_, ?_, ?_⟩
    · intro a b
      rw [mulVec_mulVec, hBd]
    · intro z b
      rw [mulVec_mulVec, hAd]
    · intro u hu
      have : A * diagonal u = B * diagonal (fun j => d j * u j) := by
        rw [← hBd, Matrix.mul_assoc, diagonal_mul_diagonal]
      rw [this]
      exact main_ineq B hBdet (colsum_B T hT) _ (fun j => mul_ne_zero (hd j) (hu j))
