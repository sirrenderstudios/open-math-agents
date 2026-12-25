import OMAStatements.S_mo_374371
import Mathlib.RingTheory.Polynomial.Vieta

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_374371.main := by
  intro n x
  constructor
  · intro h i
    by_contra hlt
    push Not at hlt
    set s : Multiset ℝ := Finset.univ.val.map x
    have hcard : s.card = n := by simp [s]
    have hprod : (s.map fun a => (X : ℝ[X]) + C a).prod =
        ∑ j ∈ Finset.range (n + 1), C (s.esymm j) * X ^ (n - j) := by
      rw [← hcard]
      simpa using Multiset.prod_X_add_C_eq_sum_esymm s
    have heval := congr_arg (eval (-x i)) hprod
    have hlhs : eval (-x i) (s.map fun a => (X : ℝ[X]) + C a).prod = 0 := by
      rw [eval_multiset_prod]
      apply Multiset.prod_eq_zero
      refine Multiset.mem_map.mpr ⟨X + C (x i), ?_, by simp⟩
      exact Multiset.mem_map.mpr ⟨x i, Multiset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩, rfl⟩
    rw [hlhs] at heval
    have hes0 : ∀ t : Multiset ℝ, t.esymm 0 = 1 := by
      rintro ⟨l⟩
      simp [Multiset.esymm, Multiset.powersetCard]
    have hrhs : 0 < eval (-x i) (∑ j ∈ Finset.range (n + 1), C (s.esymm j) * X ^ (n - j)) := by
      rw [eval_finsetSum, Finset.sum_range_succ']
      have h0 : 0 < eval (-x i) (C (s.esymm 0) * X ^ (n - 0)) := by
        rw [hes0 s]
        simp only [map_one, one_mul, Nat.sub_zero, eval_pow, eval_X]
        exact pow_pos (neg_pos.mpr hlt) n
      have hrest : 0 ≤ ∑ j ∈ Finset.range n, eval (-x i) (C (s.esymm (j + 1)) * X ^ (n - (j + 1))) := by
        apply Finset.sum_nonneg
        intro j hj
        simp only [eval_mul, eval_C, eval_pow, eval_X]
        have hj1 : 1 ≤ j + 1 := Nat.succ_le_succ (Nat.zero_le j)
        have hjn : j + 1 ≤ n := Finset.mem_range.mp hj
        exact mul_nonneg (h (j + 1) hj1 hjn) (pow_nonneg (le_of_lt (neg_pos.mpr hlt)) _)
      linarith
    linarith
  · intro hx j _ _
    rw [Multiset.esymm]
    apply Multiset.sum_nonneg
    intro p hp
    rcases Multiset.mem_map.mp hp with ⟨t, ht, rfl⟩
    apply Multiset.prod_nonneg
    intro a ha
    have hmem : a ∈ Finset.univ.val.map x :=
      Multiset.mem_of_le (Multiset.mem_powersetCard.mp ht).1 ha
    rcases Multiset.mem_map.mp hmem with ⟨i, _, rfl⟩
    exact hx i
