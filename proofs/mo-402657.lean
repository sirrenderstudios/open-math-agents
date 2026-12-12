-- Upstream: statements/mo-402657.lean (declaration OMA.S_mo_402657.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_402657
import Mathlib

open OMA.S_mo_402657 ArithmeticFunction

theorem OMA.solution : type_of% @OMA.S_mo_402657.main := by
  refine ⟨fun n p hp h3 => ?_, fun k hk => ?_, fun p hp => ?_⟩
  · unfold f
    rw [Finset.sum_eq_zero, mul_zero]
    intro d hd
    have hn : n ≠ 0 := (Nat.mem_divisors.1 hd).2
    have hdn : d * (n / d) = n := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
    have hd0 : d ≠ 0 := Nat.ne_of_gt (Nat.pos_of_mem_divisors hd)
    have he0 : n / d ≠ 0 := by
      intro h
      rw [h, mul_zero] at hdn
      exact hn hdn.symm
    by_cases h1 : Squarefree d
    · by_cases h2 : Squarefree (n / d)
      · exfalso
        have a := (Nat.squarefree_iff_factorization_le_one hd0).1 h1 p
        have b := (Nat.squarefree_iff_factorization_le_one he0).1 h2 p
        have c := (hp.pow_dvd_iff_le_factorization hn).1 h3
        rw [← hdn, Nat.factorization_mul hd0 he0] at c
        simp only [Finsupp.add_apply] at c
        omega
      · simp [moebius_eq_zero_of_not_squarefree h2]
    · simp [moebius_eq_zero_of_not_squarefree h1]
  · unfold f
    rw [Finset.sum_eq_zero, mul_zero]
    intro d hd
    have hn : k ^ 2 ≠ 0 := (Nat.mem_divisors.1 hd).2
    have hdn : d * (k ^ 2 / d) = k ^ 2 := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
    have hd0 : d ≠ 0 := Nat.ne_of_gt (Nat.pos_of_mem_divisors hd)
    have he0 : k ^ 2 / d ≠ 0 := by
      intro h
      rw [h, mul_zero] at hdn
      exact hn hdn.symm
    have hk0 : k ≠ 0 := by
      rintro rfl
      simp at hn
    by_cases h1 : Squarefree d
    · by_cases h2 : Squarefree (k ^ 2 / d)
      · have hdk : d = k := by
          apply Nat.eq_of_factorization_eq hd0 hk0
          intro p
          have a := (Nat.squarefree_iff_factorization_le_one hd0).1 h1 p
          have b := (Nat.squarefree_iff_factorization_le_one he0).1 h2 p
          have c := (Nat.squarefree_iff_factorization_le_one hk0).1 hk p
          have e := congrArg (fun m => m.factorization p) hdn
          simp only [Nat.factorization_mul hd0 he0, Nat.factorization_pow, Finsupp.add_apply,
            Finsupp.smul_apply, smul_eq_mul] at e
          omega
        rw [hdk, show k ^ 2 / k = k by
          rw [pow_two, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hk0)],
          div_self (by exact_mod_cast hk0), Real.log_one]
        simp
      · simp [moebius_eq_zero_of_not_squarefree h2]
    · simp [moebius_eq_zero_of_not_squarefree h1]
  · unfold f
    have hl : 0 ≤ Real.log p := Real.log_natCast_nonneg p
    rw [Nat.Prime.divisors hp, Finset.sum_pair hp.one_lt.ne]
    simp [Nat.div_self hp.pos, moebius_apply_prime hp, Real.log_inv, abs_of_nonneg hl]
    ring
