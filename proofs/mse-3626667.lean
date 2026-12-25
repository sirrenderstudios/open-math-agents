import OMAStatements.S_mse_3626667

theorem OMA.solution : type_of% @OMA.S_mse_3626667.main := by
  intro q k n i hq hqn hprod hdiv hk
  subst hk
  rw [pow_one] at hprod hdiv
  have hsig : ArithmeticFunction.sigma 1 q = q + 1 := by
    rw [ArithmeticFunction.sigma_one_apply, hq.divisors]
    rw [Finset.sum_pair hq.ne_one.symm]
    omega
  rw [hsig] at hprod hdiv
  have hi_le : i ≤ q + 1 := Nat.le_of_dvd (by omega) hdiv
  have hq1_le : q + 1 ≤ n := by omega
  have hmul : i * (q + 1) ≤ (q + 1) * (q + 1) := Nat.mul_le_mul_right (q + 1) hi_le
  have hsq : (q + 1) * (q + 1) ≤ n * n := Nat.mul_le_mul hq1_le hq1_le
  have hn0 : 0 < n := by omega
  nlinarith
