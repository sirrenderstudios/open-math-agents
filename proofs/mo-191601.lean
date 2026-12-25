import OMAStatements.S_mo_191601
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_191601.main := by
  intro n k hn
  have hm : 0 < k * n + 1 := Nat.succ_pos _
  refine ⟨?_, ?_, ?_⟩
  · have hX : (X : ℤ[X]) - 1 ≠ 0 := by
      intro h
      have := congr_arg (fun p => p.coeff 1) h
      simp [coeff_one] at this
    apply mul_left_cancel₀ hX
    have h1 : ((X : ℤ[X]) - 1) * ∑ i ∈ Finset.range (k * n + 1), (X : ℤ[X]) ^ i =
        (X : ℤ[X]) ^ (k * n + 1) - 1 := by
      rw [mul_comm, geom_sum_mul]
    rw [h1]
    have h2 : ∏ d ∈ (k * n + 1).divisors, cyclotomic d ℤ = (X : ℤ[X]) ^ (k * n + 1) - 1 :=
      prod_cyclotomic_eq_X_pow_sub_one hm ℤ
    rw [← h2]
    have hmem : 1 ∈ (k * n + 1).divisors := Nat.mem_divisors.mpr ⟨one_dvd _, Nat.ne_of_gt hm⟩
    rw [← Finset.mul_prod_erase _ _ hmem, cyclotomic_one]
  · intro m
    rw [finsetSum_coeff]
    apply Finset.sum_nonneg
    intro i _
    rw [coeff_X_pow]
    split_ifs <;> norm_num
  · intro z hz
    simp only [map_sum, map_pow, aeval_X]
    split_ifs with hz1
    · subst hz1
      simp
    · have hzsub : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
      apply mul_right_cancel₀ hzsub
      rw [geom_sum_mul, pow_succ, mul_comm k n, pow_mul, hz, one_pow, one_mul, one_mul]
