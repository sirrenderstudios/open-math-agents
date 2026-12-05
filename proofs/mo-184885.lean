import OMAStatements.S_mo_184885

/-!
# Scheme of commuting matrices (mo-184885)

Write `A = [[a, b], [c, d]]` and `B = [[a', b'], [c', d']]`. The four entries of
`A * B - B * A` are `b c' - b' c`, `(a - d) b' - (a' - d') b`, `(a' - d') c - (a - d) c'`
and `c b' - c' b`. So `A` and `B` commute exactly when the three listed equations hold,
over any commutative ring. Also `d ^ 2 + d (a - d) - b c = a d - b c = det A`.
Both directions are linear combinations of these entrywise identities.
-/

open OMA.S_mo_184885

theorem OMA.solution : type_of% @OMA.S_mo_184885.main := by
  intro R inst ι A δ
  constructor
  · rintro ⟨hc, hd⟩
    refine ⟨fun i j => ?_, fun i => ?_⟩
    · have h := hc i j
      have h01 := congrFun (congrFun h 0) 1
      have h10 := congrFun (congrFun h 1) 0
      have h00 := congrFun (congrFun h 0) 0
      simp only [Matrix.mul_apply, Fin.sum_univ_two] at h01 h10 h00
      unfold diff
      exact ⟨by linear_combination h01, by linear_combination -h10, by linear_combination h00⟩
    · rw [← hd i, Matrix.det_fin_two]
      unfold diff
      ring
  · rintro ⟨hc, hd⟩
    refine ⟨fun i j => ?_, fun i => ?_⟩
    · obtain ⟨h1, h2, h3⟩ := hc i j
      unfold diff at h1 h2
      ext a b
      fin_cases a <;> fin_cases b
      · simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two]
        linear_combination h3
      · simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two]
        linear_combination h1
      · simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two]
        linear_combination -h2
      · simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two]
        linear_combination -h3
    · rw [← hd i, Matrix.det_fin_two]
      unfold diff
      ring
