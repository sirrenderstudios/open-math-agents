import OMAStatements.S_mo_307775

open OMA.S_mo_307775 in
theorem OMA.solution : type_of% @OMA.S_mo_307775.main := by
  intro M
  obtain ⟨N, hN⟩ := exists_nat_gt (max M 1)
  set w : ℝ := 2 * Real.pi * N with hw
  have hN1 : (1 : ℝ) < N := lt_of_le_of_lt (le_max_right _ _) hN
  have hwpos : 0 < w := by positivity
  have dx : ∀ t, HasDerivAt (fun t => 1 / 2 + Real.cos (w * t) / 2) (-(Real.sin (w * t) * w) / 2) t := by
    intro t
    have := ((hasDerivAt_id t).const_mul w).cos
    simpa using (this.div_const 2).const_add (1 / 2)
  have dy : ∀ t, HasDerivAt (fun t => 1 / 2 + Real.sin (w * t) / 2) (Real.cos (w * t) * w / 2) t := by
    intro t
    have := ((hasDerivAt_id t).const_mul w).sin
    simpa using (this.div_const 2).const_add (1 / 2)
  have dx2 : ∀ t, HasDerivAt (fun t => -(Real.sin (w * t) * w) / 2) (-(Real.cos (w * t) * w * w) / 2) t := by
    intro t
    have := ((hasDerivAt_id t).const_mul w).sin
    simpa using ((this.mul_const w).neg.div_const 2)
  have dy2 : ∀ t, HasDerivAt (fun t => Real.cos (w * t) * w / 2) (-(Real.sin (w * t) * w * w) / 2) t := by
    intro t
    have := ((hasDerivAt_id t).const_mul w).cos
    simpa [neg_mul, neg_div] using ((this.mul_const w).div_const 2)
  have Dx : deriv (fun t => 1 / 2 + Real.cos (w * t) / 2) = fun t => -(Real.sin (w * t) * w) / 2 :=
    funext fun t => (dx t).deriv
  have Dy : deriv (fun t => 1 / 2 + Real.sin (w * t) / 2) = fun t => Real.cos (w * t) * w / 2 :=
    funext fun t => (dy t).deriv
  have hs : ∀ t, speed (fun t => 1 / 2 + Real.cos (w * t) / 2) (fun t => 1 / 2 + Real.sin (w * t) / 2) t = w / 2 := by
    intro t
    unfold speed
    rw [Dx, Dy]
    have h := Real.sin_sq_add_cos_sq (w * t)
    rw [show (-(Real.sin (w * t) * w) / 2) ^ 2 + (Real.cos (w * t) * w / 2) ^ 2 = (w / 2) ^ 2 by
      linear_combination (w / 2) ^ 2 * h]
    exact Real.sqrt_sq (by positivity)
  refine ⟨fun t => 1 / 2 + Real.cos (w * t) / 2, fun t => 1 / 2 + Real.sin (w * t) / 2,
    fun k => by fun_prop, fun k => by fun_prop, ?_, ?_, ?_, ?_⟩
  · intro t
    simp only
    rw [show w * (t + 1) = w * t + N * (2 * Real.pi) by rw [hw]; ring, Real.cos_add_nat_mul_two_pi]
  · intro t
    simp only
    rw [show w * (t + 1) = w * t + N * (2 * Real.pi) by rw [hw]; ring, Real.sin_add_nat_mul_two_pi]
  · intro t _
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · linarith [Real.neg_one_le_cos (w * t)]
    · linarith [Real.cos_le_one (w * t)]
    · linarith [Real.neg_one_le_sin (w * t)]
    · linarith [Real.sin_le_one (w * t)]
    · rw [hs, hw]
      have := Real.pi_gt_three
      have hM : M < N := lt_of_le_of_lt (le_max_left _ _) hN
      nlinarith
  · intro t
    unfold curvature
    rw [hs, Dx, Dy, (dx2 t).deriv, (dy2 t).deriv]
    have h := Real.sin_sq_add_cos_sq (w * t)
    rw [show -(Real.sin (w * t) * w) / 2 * (-(Real.sin (w * t) * w * w) / 2) -
        Real.cos (w * t) * w / 2 * (-(Real.cos (w * t) * w * w) / 2) = w ^ 3 / 4 by
      linear_combination (w ^ 3 / 4) * h]
    rw [abs_of_pos (by positivity)]
    field_simp
    ring
