import OMAStatements.S_mo_273939
import Mathlib

open ArithmeticFunction OMA.S_mo_273939

theorem OMA.solution : type_of% @OMA.S_mo_273939.main := by
  have key : ∀ n : ℕ, n ≠ 0 →
      dedekindPsi n = ∏ p ∈ n.primeFactors, p ^ (n.factorization p - 1) * (p + 1) :=
    fun n hn => by rw [dedekindPsi, if_neg hn]
  have sig : ∀ n : ℕ, n ≠ 0 → sigma 1 n =
      ∏ p ∈ n.primeFactors, ∑ j ∈ Finset.range (n.factorization p + 1), p ^ j := by
    intro n hn
    rw [isMultiplicative_sigma.multiplicative_factorization _ hn, Finsupp.prod,
      Nat.support_factorization]
    exact Finset.prod_congr rfl fun p hp =>
      sigma_one_apply_prime_pow (Nat.prime_of_mem_primeFactors hp)
  have loc : ∀ p k : ℕ, 2 ≤ p → 1 ≤ k →
      p ^ (k - 1) * (p + 1) ≤ ∑ j ∈ Finset.range (k + 1), p ^ j ∧
      (p ^ (k - 1) * (p + 1) = ∑ j ∈ Finset.range (k + 1), p ^ j ↔ k = 1) := by
    intro p k hp hk
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.add_sub_cancel, pow_succ]
    have hpos : j ≠ 0 → 0 < ∑ i ∈ Finset.range j, p ^ i := fun hj =>
      Finset.sum_pos (fun i _ => by positivity) (Finset.nonempty_range_iff.2 hj)
    refine ⟨by nlinarith [Nat.zero_le (∑ i ∈ Finset.range j, p ^ i)], ?_⟩
    constructor
    · intro h
      by_contra hne
      have := hpos (by omega)
      nlinarith
    · intro h
      obtain rfl : j = 0 := by omega
      simp [add_comm]
  have P : ∀ n : ℕ, n ≠ 0 → ∀ p ∈ n.primeFactors, 2 ≤ p ∧ 1 ≤ n.factorization p := by
    intro n hn p hp
    have hp' := Nat.prime_of_mem_primeFactors hp
    exact ⟨hp'.two_le, hp'.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hp)⟩
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    have hn' : (n : ℚ) = ∏ p ∈ n.primeFactors, (p : ℚ) ^ (n.factorization p) := by
      conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn]
      simp [Finsupp.prod, Nat.support_factorization]
    rw [key n hn, hn']
    push_cast
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    obtain ⟨-, hk⟩ := P n hn p hp
    obtain ⟨j, hj⟩ : ∃ j, n.factorization p = j + 1 := ⟨_, (Nat.sub_add_cancel hk).symm⟩
    rw [hj, Nat.add_sub_cancel, pow_succ]
    have : (p : ℚ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
    first | (field_simp; done) | (field_simp; ring)
  · intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [dedekindPsi]
    rw [key n hn, sig n hn]
    exact Finset.prod_le_prod' fun p hp => (loc p _ (P n hn p hp).1 (P n hn p hp).2).1
  · intro n hn
    rw [key n hn, sig n hn, Nat.squarefree_iff_factorization_le_one hn]
    constructor
    · intro h p
      by_contra hp
      push_neg at hp
      have hpm : p ∈ n.primeFactors := by
        rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.2 (by omega)
      have hL := loc p _ (P n hn p hpm).1 (P n hn p hpm).2
      have hlt : p ^ (n.factorization p - 1) * (p + 1) <
          ∑ j ∈ Finset.range (n.factorization p + 1), p ^ j :=
        lt_of_le_of_ne hL.1 (fun e => by have := hL.2.1 e; omega)
      rw [← Finset.mul_prod_erase _ _ hpm, ← Finset.mul_prod_erase _ _ hpm] at h
      have hA : ∏ i ∈ n.primeFactors.erase p, i ^ (n.factorization i - 1) * (i + 1) ≤
          ∏ i ∈ n.primeFactors.erase p, ∑ j ∈ Finset.range (n.factorization i + 1), i ^ j :=
        Finset.prod_le_prod' fun i hi =>
          (loc i _ (P n hn i (Finset.mem_of_mem_erase hi)).1
            (P n hn i (Finset.mem_of_mem_erase hi)).2).1
      have hApos : 0 < ∏ i ∈ n.primeFactors.erase p, i ^ (n.factorization i - 1) * (i + 1) :=
        Finset.prod_pos fun i hi =>
          Nat.mul_pos (pow_pos (by have := (P n hn i (Finset.mem_of_mem_erase hi)).1; omega) _)
            (Nat.succ_pos _)
      exact absurd h (ne_of_lt ((Nat.mul_lt_mul_of_pos_right hlt hApos).trans_le
        (Nat.mul_le_mul_left _ hA)))
    · intro h
      exact Finset.prod_congr rfl fun p hp =>
        (loc p _ (P n hn p hp).1 (P n hn p hp).2).2.2 (le_antisymm (h p) (P n hn p hp).2)
