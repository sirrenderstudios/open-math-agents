import OMAStatements.S_mo_396048

open Polynomial

private lemma not_isUnit_of_natDegree_pos {p : ℚ[X]} (hp : 0 < p.natDegree) : ¬ IsUnit p := by
  intro hu
  have h0 : p.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
  omega

theorem OMA.solution : type_of% @OMA.S_mo_396048.main := by
  have h1_irr : Irreducible (X - C 1 : ℚ[X]) := Polynomial.irreducible_X_sub_C 1
  have h1_comp : (X - C 1 : ℚ[X]).comp (X ^ 2) = (X - C 1) * (X + C 1) := by
    simp [sub_comp, X_comp]
    ring
  have h1_red : ¬ Irreducible ((X - C 1 : ℚ[X]).comp (X ^ 2)) := by
    rw [h1_comp]
    intro hirr
    rcases hirr.isUnit_or_isUnit rfl with hu | hu
    · have hd : (X - C 1 : ℚ[X]).natDegree = 1 := by compute_degree!
      exact not_isUnit_of_natDegree_pos (by omega) hu
    · have hd : (X + C 1 : ℚ[X]).natDegree = 1 := by compute_degree!
      exact not_isUnit_of_natDegree_pos (by omega) hu
  have h2_comp : (X ^ 2 + C 4 : ℚ[X]).comp (X ^ 2) =
      (X ^ 2 + C 2 * X + C 2) * (X ^ 2 - C 2 * X + C 2) := by
    simp only [add_comp, pow_comp, X_comp, C_comp]
    simp only [map_ofNat]
    ring
  have h2_red : ¬ Irreducible ((X ^ 2 + C 4 : ℚ[X]).comp (X ^ 2)) := by
    rw [h2_comp]
    intro hirr
    rcases hirr.isUnit_or_isUnit rfl with hu | hu
    · have hd : (X ^ 2 + C 2 * X + C 2 : ℚ[X]).natDegree = 2 := by compute_degree!
      exact not_isUnit_of_natDegree_pos (by omega) hu
    · have hd : (X ^ 2 - C 2 * X + C 2 : ℚ[X]).natDegree = 2 := by compute_degree!
      exact not_isUnit_of_natDegree_pos (by omega) hu
  have h2_irr : Irreducible (X ^ 2 + C 4 : ℚ[X]) := by
    have hdeg : (X ^ 2 + C 4 : ℚ[X]).natDegree = 2 := by compute_degree!
    refine ⟨not_isUnit_of_natDegree_pos (by omega), ?_⟩
    intro a b hab
    have hab_ne : a * b ≠ 0 := by
      rw [← hab]
      intro h0
      have := congr_arg (fun p : ℚ[X] => p.eval 0) h0
      simp at this
    have ha0 : a ≠ 0 := left_ne_zero_of_mul hab_ne
    have hb0 : b ≠ 0 := right_ne_zero_of_mul hab_ne
    have hsum : a.natDegree + b.natDegree = 2 := by
      rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hdeg]
    by_cases ha : a.natDegree = 0
    · left
      rw [Polynomial.eq_C_of_natDegree_eq_zero ha]
      exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by
        intro hc
        apply ha0
        rw [Polynomial.eq_C_of_natDegree_eq_zero ha, hc, map_zero]))
    · by_cases hb : b.natDegree = 0
      · right
        rw [Polynomial.eq_C_of_natDegree_eq_zero hb]
        exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by
          intro hc
          apply hb0
          rw [Polynomial.eq_C_of_natDegree_eq_zero hb, hc, map_zero]))
      · have ha1 : a.natDegree = 1 := by omega
        obtain ⟨r, hr⟩ := Polynomial.exists_root_of_degree_eq_one (by
          rw [Polynomial.degree_eq_natDegree ha0, ha1]; rfl)
        have hroot : (X ^ 2 + C 4 : ℚ[X]).eval r = 0 := by
          rw [hab, Polynomial.eval_mul, Polynomial.IsRoot.def.mp hr, zero_mul]
        simp at hroot
        nlinarith [sq_nonneg r]
  exact ⟨⟨h1_irr, h1_red⟩, ⟨h2_irr, h2_red, h2_comp⟩⟩
