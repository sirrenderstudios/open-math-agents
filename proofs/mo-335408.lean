-- Upstream: statements/mo-335408.lean (declaration OMA.S_mo_335408.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_335408
import Mathlib

open OMA.S_mo_335408

namespace OMA.Aux_mo_335408

open Finset

theorem coeff_prod {K : Type*} [Field K] (a : ℕ → K) (Q : Polynomial K) (k n : ℕ)
    (hQ : Q.natDegree ≤ k) (hn : k ≤ n) :
    PowerSeries.coeff n ((Q : PowerSeries K) * PowerSeries.mk a) =
      ∑ i ∈ range (k + 1), Q.coeff i * a (n - i) := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Polynomial.coeff_coe, PowerSeries.coeff_mk]
  symm
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro i _ hni
  simp only [Finset.mem_range] at hni
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]

theorem part1 (K : Type*) [Field K] (a : ℕ → K) (k : ℕ) :
    DenominatorBound a k ↔ RecurrenceBound a k := by
  constructor
  · rintro ⟨P, Q, hQ0, hQk, hPQ⟩
    refine ⟨Q.coeff, hQ0, max (P.natDegree + 1) k, fun n hn => ?_⟩
    rw [← coeff_prod a Q k n hQk (by omega), hPQ, Polynomial.coeff_coe]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  · rintro ⟨c, hc0, N, hN⟩
    classical
    let Q : Polynomial K := ∑ i ∈ range (k + 1), Polynomial.C (c i) * Polynomial.X ^ i
    have hQc : ∀ j, Q.coeff j = if j < k + 1 then c j else 0 := by
      intro j
      simp [Q, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow]
    have hQk : Q.natDegree ≤ k := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro j hj
      rw [hQc]
      have : ¬ j < k + 1 := by
        have : k < j := by exact_mod_cast hj
        omega
      simp [this]
    let M := max N k + 1
    refine ⟨PowerSeries.trunc M ((Q : PowerSeries K) * PowerSeries.mk a), Q, ?_, hQk, ?_⟩
    · rw [hQc]; simp [hc0]
    · ext n
      rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc]
      split_ifs with hn
      · rfl
      · rw [coeff_prod a Q k n hQk (by omega)]
        rw [← hN n (by omega)]
        apply Finset.sum_congr rfl
        intro i hi
        rw [hQc, if_pos (Finset.mem_range.mp hi)]

theorem count_formula (p d' : ℕ) (hp : p.Prime) (n : ℕ) :
    counts p (d' + 1) n = (p : ℚ) ^ (n - (n + d') / (d' + 1)) := by
  unfold counts
  set m := (n + d') / (d' + 1) with hm
  have hmn : m ≤ n := by
    have h1 : (n + d') / (d' + 1) < n + 1 := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]
      nlinarith
    omega
  have key : ∀ x : ℕ, p ^ n ∣ (x + 1) ^ (d' + 1) ↔ p ^ m ∣ x + 1 := by
    intro x
    rw [hp.pow_dvd_iff_le_factorization (pow_ne_zero _ (Nat.succ_ne_zero x)),
      hp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero x), Nat.factorization_pow]
    simp only [Finsupp.smul_apply, smul_eq_mul]
    generalize (x + 1).factorization p = v
    rw [hm, Nat.div_le_iff_le_mul_add_pred (by omega)]
    simp only [Nat.add_sub_cancel]
    constructor <;> intro h <;> nlinarith
  rw [Finset.filter_congr (fun x _ => key x), Nat.card_multiples, Nat.pow_div hmn hp.pos]
  push_cast
  rfl

end OMA.Aux_mo_335408

open OMA.Aux_mo_335408 Finset in
theorem OMA.solution : type_of% @OMA.S_mo_335408.main := by
  refine ⟨part1, ?_⟩
  intro p d hp hd k
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  rw [part1]
  have hp1 : (1 : ℚ) < p := by exact_mod_cast hp.one_lt
  have hp0 : (p : ℚ) ≠ 0 := by positivity
  set a := counts p (d' + 1) with ha
  have hval : ∀ q r : ℕ, r ≤ d' → a ((d' + 1) * q + r + 1) = (p : ℚ) ^ (d' * q + r) := by
    intro q r hr
    rw [ha, count_formula p d' hp]
    congr 1
    have hdiv : ((d' + 1) * q + r + 1 + d') / (d' + 1) = q + 1 := by
      apply Nat.div_eq_of_lt_le
      · nlinarith
      · nlinarith
    rw [hdiv]
    apply Nat.sub_eq_of_eq_add
    ring
  have hval0 : ∀ q : ℕ, a ((d' + 1) * q) = (p : ℚ) ^ (d' * q) := by
    intro q
    rw [ha, count_formula p d' hp]
    congr 1
    have hdiv : ((d' + 1) * q + d') / (d' + 1) = q := by
      apply Nat.div_eq_of_lt_le
      · nlinarith
      · nlinarith
    rw [hdiv]
    apply Nat.sub_eq_of_eq_add
    ring
  have hpos : ∀ n, a n ≠ 0 := by
    intro n
    rw [ha, count_formula p d' hp]
    positivity
  constructor
  · rintro ⟨c, hc0, N, hN⟩
    by_contra hlt
    push_neg at hlt
    classical
    let S := (range (k + 1)).filter (fun i => c i ≠ 0)
    have hS : S.Nonempty := ⟨0, by simp [S, hc0]⟩
    set j := S.max' hS with hj
    have hjS : j ∈ S := S.max'_mem hS
    simp only [S, Finset.mem_filter, Finset.mem_range] at hjS
    have hjmax : ∀ i, j < i → i < k + 1 → c i = 0 := by
      intro i hji hik
      by_contra hci
      have : i ∈ S := by simp [S, hik, hci]
      have := S.le_max' i this
      omega
    have hred : ∀ n ≥ N, ∑ i ∈ range (j + 1), c i * a (n - i) = 0 := by
      intro n hn
      rw [← hN n hn]
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro i hi hni
      simp only [Finset.mem_range] at hi hni
      rw [hjmax i (by omega) hi, zero_mul]
    rcases Nat.eq_zero_or_pos j with hj0 | hj0
    · have := hred N le_rfl
      rw [hj0] at this hjS
      simp at this
      rcases this with h | h
      · exact hjS.2 h
      · exact hpos _ h
    · -- two windows
      set q := N with hq
      have hqN : N ≤ (d' + 1) * q := by nlinarith
      set L : ℚ := (p : ℚ) ^ (d' * q) with hL
      have hS1 := hred ((d' + 1) * q + 1 + j) (by omega)
      have hS2 := hred ((d' + 1) * q + j) (by omega)
      have e1 : ∀ i ∈ range (j + 1),
          c i * a ((d' + 1) * q + 1 + j - i) = c i * (L * (p : ℚ) ^ (j - i)) := by
        intro i hi
        simp only [Finset.mem_range] at hi
        have : (d' + 1) * q + 1 + j - i = (d' + 1) * q + (j - i) + 1 := by omega
        rw [this, hval q (j - i) (by omega), pow_add]
      have e2 : ∀ i ∈ range j,
          c i * a ((d' + 1) * q + j - i) = c i * (L * (p : ℚ) ^ (j - i - 1)) := by
        intro i hi
        simp only [Finset.mem_range] at hi
        have : (d' + 1) * q + j - i = (d' + 1) * q + (j - i - 1) + 1 := by omega
        rw [this, hval q (j - i - 1) (by omega), pow_add]
      rw [Finset.sum_congr rfl e1] at hS1
      rw [Finset.sum_range_succ, Finset.sum_congr rfl e2, Nat.add_sub_cancel, hval0] at hS2
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one] at hS1
      have e3 : ∑ i ∈ range j, c i * (L * (p : ℚ) ^ (j - i)) =
          (p : ℚ) * ∑ i ∈ range j, c i * (L * (p : ℚ) ^ (j - i - 1)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        simp only [Finset.mem_range] at hi
        have : j - i = (j - i - 1) + 1 := by omega
        rw [this, pow_succ, Nat.add_sub_cancel]
        ring
      rw [e3] at hS1
      have hL0 : L ≠ 0 := by positivity
      have : c j * L * ((p : ℚ) - 1) = 0 := by linear_combination (p : ℚ) * hS2 - hS1
      rcases mul_eq_zero.mp this with h | h
      · rcases mul_eq_zero.mp h with h | h
        · exact hjS.2 h
        · exact hL0 h
      · linarith
  · intro hdk
    classical
    refine ⟨fun i => if i = 0 then 1 else if i = d' + 1 then -(p : ℚ) ^ d' else 0, by simp,
      d' + 1, fun n hn => ?_⟩
    obtain ⟨t, rfl⟩ : ∃ t, n = t + (d' + 1) := ⟨n - (d' + 1), by omega⟩
    have hsplit : ∀ i ∈ range (k + 1),
        (if i = 0 then (1 : ℚ) else if i = d' + 1 then -(p : ℚ) ^ d' else 0) *
          a (t + (d' + 1) - i) =
        (if i = 0 then a (t + (d' + 1)) else 0) +
          (if i = d' + 1 then -(p : ℚ) ^ d' * a t else 0) := by
      intro i _
      by_cases h0 : i = 0
      · subst h0; simp
      · by_cases h1 : i = d' + 1
        · subst h1; simp
        · simp [h0, h1]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.sum_ite_eq']
    simp only [Finset.mem_range, show 0 < k + 1 by omega, show d' + 1 < k + 1 by omega,
      if_true]
    rw [ha, count_formula p d' hp, count_formula p d' hp]
    have hdiv : (t + (d' + 1) + d') / (d' + 1) = (t + d') / (d' + 1) + 1 := by
      rw [show t + (d' + 1) + d' = (t + d') + (d' + 1) by ring, Nat.add_div_right _ (by omega)]
    have hle : (t + d') / (d' + 1) ≤ t := by
      have : (t + d') / (d' + 1) < t + 1 := by
        rw [Nat.div_lt_iff_lt_mul (by omega)]
        nlinarith
      omega
    rw [hdiv]
    have hexp : t + (d' + 1) - ((t + d') / (d' + 1) + 1) = d' + (t - (t + d') / (d' + 1)) := by
      omega
    rw [hexp, pow_add]
    ring
