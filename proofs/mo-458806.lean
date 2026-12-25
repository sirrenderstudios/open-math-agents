import OMAStatements.S_mo_458806

theorem OMA.solution : type_of% @OMA.S_mo_458806.main := by
  intro z
  constructor
  · intro h
    by_cases hz : z = 0
    · exfalso
      exact h 2 Nat.prime_two (by rw [hz]; exact dvd_zero _)
    · by_cases h1 : z.natAbs = 1
      · rcases Int.natAbs_eq z with hpos | hneg
        · left; omega
        · right; omega
      · exfalso
        have hp : z.natAbs.minFac.Prime := Nat.minFac_prime h1
        have hdvd : (z.natAbs.minFac : ℤ) ∣ z :=
          Int.natCast_dvd.mpr (Nat.minFac_dvd z.natAbs)
        exact h z.natAbs.minFac hp hdvd
  · rintro (rfl | rfl) p hp hdvd
    · have h1 : p ∣ 1 := Int.natCast_dvd_natCast.mp hdvd
      exact hp.not_dvd_one h1
    · have h1 : p ∣ 1 := Int.natCast_dvd_natCast.mp (dvd_neg.mp hdvd)
      exact hp.not_dvd_one h1
