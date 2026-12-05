import OMAStatements.S_mo_403515

-- Part 1: functions on the orbit space G / zpowers a are exactly the a-periodic functions (Quotient.lift).
-- Part 2: positive reals via exp: multiplicative period omega is additive period log omega.

theorem OMA.solution : type_of% @OMA.S_mo_403515.main := by
  refine ⟨fun G A _ a => ?_, fun ω hω f => ?_⟩
  · refine ⟨{ toFun := fun F => ⟨fun x => F (Quotient.mk _ x), fun n x => ?_⟩
              invFun := fun f => Quotient.lift f.1 ?_
              left_inv := fun F => ?_
              right_inv := fun f => ?_ }, fun F x => rfl⟩
    · apply congrArg F
      apply Quotient.sound
      show (QuotientGroup.rightRel _) _ _
      rw [QuotientGroup.rightRel_apply]
      simpa using (Subgroup.zpow_mem_zpowers a n)⁻¹
    · intro x y h
      change (QuotientGroup.rightRel _) _ _ at h
      rw [QuotientGroup.rightRel_apply] at h
      obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp h
      have : y = a ^ n * x := by rw [hn]; group
      rw [this, f.2]
    · funext q
      induction q using Quotient.inductionOn
      rfl
    · rfl
  · constructor
    · intro h t
      have := h 1 ⟨Real.exp t, Real.exp_pos t⟩
      simp only [zpow_one] at this
      simp only
      rw [← this]
      congr 2
      rw [Real.exp_add, Real.exp_log hω, mul_comm]
    · intro h n x
      have := (h.zsmul n) (Real.log x.1)
      simp only [Real.exp_log x.2] at this
      rw [← this]
      congr 2
      rw [Real.exp_add, Real.exp_log x.2, zsmul_eq_mul, mul_comm (n : ℝ), Real.exp_mul,
        Real.exp_log hω, Real.rpow_intCast, mul_comm]

