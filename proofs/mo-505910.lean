import OMAStatements.S_mo_505910

/-!
Proof. The partial derivatives of `x = X 0` and `y = X 1` are `1` or `0`, so `pderiv_pow` and the
Leibniz rule give the three minors `minor(x^2, y^2) = 4xy`, `minor(x^2, xy^2) = 4x^2y` and
`minor(y^2, xy^2) = -2y^3`; enumerating the pairs `i < j` of `Fin 2` and `Fin 3` identifies the two
Jacobian ideals. The two ideals `(x^2, y^2)` and `(x^2, y^2, xy^2)` agree since `xy^2 = x * y^2`.
For the strict inclusion, `(4xy) ≤ Jac(x^2, y^2, xy^2)` because `4xy` is a generator, and
`-2y^3` is not a multiple of `4xy`: every multiple of `x` has zero coefficient at the monomial
`y^3`, while `-2y^3` has coefficient `-2` there.
-/

open OMA.S_mo_505910

theorem OMA.solution : type_of% @OMA.S_mo_505910.main := by
  have dx0 : MvPowerSeries.pderiv ℂ 0 x = 1 := MvPowerSeries.pderiv_X_self
  have dx1 : MvPowerSeries.pderiv ℂ 1 x = 0 := MvPowerSeries.pderiv_X_of_ne (by decide)
  have dy0 : MvPowerSeries.pderiv ℂ 0 y = 0 := MvPowerSeries.pderiv_X_of_ne (by decide)
  have dy1 : MvPowerSeries.pderiv ℂ 1 y = 1 := MvPowerSeries.pderiv_X_self
  have m01 : minor (x^2) (y^2) = 4*x*y := by
    simp only [minor, MvPowerSeries.pderiv_pow, dx0, dx1, dy0, dy1]
    (try norm_num)
    try ring
  have m02 : minor (x^2) (x*y^2) = 4*x^2*y := by
    simp only [minor, MvPowerSeries.pderiv_pow, Derivation.leibniz, smul_eq_mul,
      dx0, dx1, dy0, dy1]
    (try norm_num)
    try ring
  have m12 : minor (y^2) (x*y^2) = -2*y^3 := by
    simp only [minor, MvPowerSeries.pderiv_pow, Derivation.leibniz, smul_eq_mul,
      dx0, dx1, dy0, dy1]
    (try norm_num)
    try ring
  have J2 : Jac ![x^2, y^2] = Ideal.span {4*x*y} := by
    unfold Jac
    congr 1
    ext p
    simp [Fin.exists_fin_two, m01]
  have J3 : Jac ![x^2, y^2, x*y^2] = Ideal.span {4*x*y, 4*x^2*y, -2*y^3} := by
    unfold Jac
    congr 1
    ext p
    simp [Fin.exists_fin_succ, m01, m02, m12, or_assoc]
  have hnot : (-2 * y^3 : R) ∉ Ideal.span {4 * x * y} := by
    intro h
    rw [Ideal.mem_span_singleton'] at h
    obtain ⟨a, ha⟩ := h
    have h1 := congrArg (MvPowerSeries.coeff (Finsupp.single (1:Fin 2) 3)) ha
    have e1 : a * (4 * x * y) = (a * 4 * y) * MvPowerSeries.X 0 := by ring
    have e2 : (-2 * y^3 : R) = MvPowerSeries.C (-2 : ℂ) * MvPowerSeries.X 1 ^ 3 := by
      rw [map_neg, map_ofNat]; try rfl
    have hle : ¬ (Finsupp.single (0:Fin 2) 1 ≤ Finsupp.single (1:Fin 2) 3) := fun h => by
      simpa using h 0
    rw [e1, e2, MvPowerSeries.X_def, MvPowerSeries.coeff_mul_monomial, if_neg hle,
      MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_X_pow, if_pos rfl] at h1
    norm_num at h1
  refine ⟨?_, J2, J3, ?_⟩
  · apply le_antisymm
    · apply Ideal.span_mono
      intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp ⊢
      tauto
    · rw [Ideal.span_le]
      intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl
      · exact Ideal.subset_span (by simp)
      · exact Ideal.subset_span (by simp)
      · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
  · rw [J2, J3]
    refine lt_of_le_of_ne (Ideal.span_mono (Set.singleton_subset_iff.mpr (by simp))) ?_
    intro h
    apply hnot
    rw [h]
    exact Ideal.subset_span (by simp)
