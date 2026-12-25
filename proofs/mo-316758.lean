import OMAStatements.S_mo_316758

theorem OMA.solution : type_of% @OMA.S_mo_316758.main := by
  intro n A B _ _ hA hB i
  rw [Polynomial.coeff_mul]
  refine ⟨Finset.sum_nonneg (fun p _ => mul_nonneg (hA p.1) (hB p.2)), ?_⟩
  constructor
  · intro hpos
    by_contra hnone
    push Not at hnone
    refine not_le_of_gt hpos (Finset.sum_nonpos ?_)
    intro p hp
    have hp' : p.1 + p.2 = i := by simpa using hp
    have hA0 := hA p.1
    have hB0 := hB p.2
    by_cases hAp : 0 < A.coeff p.1
    · have hBeq : B.coeff p.2 = 0 := le_antisymm (hnone p.1 p.2 hp' hAp) hB0
      rw [hBeq, mul_zero]
    · have hAeq : A.coeff p.1 = 0 := le_antisymm (not_lt.mp hAp) hA0
      rw [hAeq, zero_mul]
  · rintro ⟨j, k, hjk, hAj, hBk⟩
    refine lt_of_lt_of_le (mul_pos hAj hBk) ?_
    refine Finset.single_le_sum (a := (j, k)) (f := fun p : ℕ × ℕ => A.coeff p.1 * B.coeff p.2)
      (fun p _ => mul_nonneg (hA p.1) (hB p.2)) ?_
    simpa using hjk
