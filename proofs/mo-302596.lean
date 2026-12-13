import OMAStatements.S_mo_302596
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_302596.main := by
  have key : ∀ (n : ℕ) (S : Finset ℕ), n ≠ 0 → n.primeFactors ⊆ S → (∀ p ∈ S, p.Prime) →
      ∏ p ∈ S, ((p : ℝ)) ^ (padicValNat p n) = (n : ℝ) := by
    intro n S hn hS hprime
    rw [← Finset.prod_subset hS (fun p hpS hp => ?_)]
    · conv_rhs => rw [← Nat.factorization_prod_pow_eq_self hn]
      rw [Finsupp.prod, Nat.support_factorization, Nat.cast_prod]
      refine Finset.prod_congr rfl fun p hp => ?_
      rw [Nat.cast_pow, Nat.factorization_def n (Nat.prime_of_mem_primeFactors hp)]
    · have hpp := hprime p hpS
      have hnd : ¬ p ∣ n := fun hd => hp (Nat.mem_primeFactors.2 ⟨hpp, hd, hn⟩)
      rw [padicValNat.eq_zero_of_not_dvd hnd, pow_zero]
  intro x hx
  have hnum : x.num.natAbs ≠ 0 := Int.natAbs_ne_zero.2 (Rat.num_ne_zero.2 hx)
  have hden : x.den ≠ 0 := x.den_nz
  have hS : ∀ p ∈ x.num.natAbs.primeFactors ∪ x.den.primeFactors, p.Prime := by
    intro p hp
    rcases Finset.mem_union.1 hp with h | h <;> exact Nat.prime_of_mem_primeFactors h
  have hterm : ∀ p ∈ x.num.natAbs.primeFactors ∪ x.den.primeFactors,
      (p : ℝ) ^ (-padicValRat p x) =
        (p : ℝ) ^ (padicValNat p x.den) / (p : ℝ) ^ (padicValNat p x.num.natAbs) := by
    intro p hp
    have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hS p hp).ne_zero
    have e : -padicValRat p x = ((padicValNat p x.den : ℕ) : ℤ) - ((padicValNat p x.num.natAbs : ℕ) : ℤ) := by
      unfold padicValRat padicValInt
      ring
    rw [e, zpow_sub₀ hp0, zpow_natCast, zpow_natCast]
  rw [Finset.prod_congr rfl hterm, Finset.prod_div_distrib,
    key x.den _ hden Finset.subset_union_right hS,
    key x.num.natAbs _ hnum Finset.subset_union_left hS]
  have hd : (0 : ℝ) < x.den := Nat.cast_pos.2 x.den_pos
  have hn : (0 : ℝ) < (x.num.natAbs : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hnum)
  have habs : |(x : ℝ)| = (x.num.natAbs : ℝ) / x.den := by
    rw [Rat.cast_def, abs_div, Nat.cast_natAbs, Int.cast_abs, abs_of_pos hd]
  rw [habs]
  field_simp
