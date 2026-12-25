import OMAStatements.S_mo_238012

private def sl2List : Finset (Matrix (Fin 2) (Fin 2) (ZMod 2)) :=
  { !![1, 0; 0, 1], !![1, 1; 0, 1], !![1, 0; 1, 1],
    !![0, 1; 1, 0], !![1, 1; 1, 0], !![0, 1; 1, 1] }

private lemma det_eq_one_iff_mem (M : Matrix (Fin 2) (Fin 2) (ZMod 2)) :
    M.det = 1 ↔ M ∈ sl2List := by
  revert M
  decide

private lemma sum_three_sl2_det_zero :
    ∀ B ∈ sl2List, ∀ C ∈ sl2List, ∀ D ∈ sl2List,
      B ≠ C → B ≠ D → C ≠ D → (B + C + D).det = 0 := by
  decide

private lemma exists_three_sl2_of_det_zero :
    ∀ A : Matrix (Fin 2) (Fin 2) (ZMod 2), A.det = 0 →
      ∃ B ∈ sl2List, ∃ C ∈ sl2List, ∃ D ∈ sl2List,
        B ≠ C ∧ B ≠ D ∧ C ≠ D ∧ A = B + C + D := by
  decide

theorem OMA.solution : type_of% @OMA.S_mo_238012.main := by
  intro A
  constructor
  · rintro ⟨B, C, D, hB, hC, hD, hBC, hBD, hCD, rfl⟩
    exact sum_three_sl2_det_zero B ((det_eq_one_iff_mem B).mp hB)
      C ((det_eq_one_iff_mem C).mp hC) D ((det_eq_one_iff_mem D).mp hD) hBC hBD hCD
  · intro hA
    rcases exists_three_sl2_of_det_zero A hA with ⟨B, hB, C, hC, D, hD, hBC, hBD, hCD, rfl⟩
    exact ⟨B, C, D, (det_eq_one_iff_mem B).mpr hB, (det_eq_one_iff_mem C).mpr hC,
      (det_eq_one_iff_mem D).mpr hD, hBC, hBD, hCD, rfl⟩
