-- Upstream: statements/mo-298868.lean (declaration OMA.S_mo_298868.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_298868
import Mathlib

open OMA.S_mo_298868

namespace OMA.S_mo_298868.Aux

theorem pow_eq (n k : ℕ) : natIntPow n k = (n : ℤ) ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [natIntPow, ih, pow_succ]

noncomputable def val (n : ℕ) (x : ℤ × ℕ) : ℚ := (x.1 : ℚ) / (n : ℚ) ^ x.2

theorem nadEq_iff (n : ℕ) (hn : 2 ≤ n) (x y : ℤ × ℕ) : NadEq n x y ↔ val n x = val n y := by
  have h0 : (n : ℚ) ≠ 0 := by have : (2 : ℚ) ≤ n := by exact_mod_cast hn
                              linarith
  unfold NadEq val
  rw [pow_eq, pow_eq, div_eq_div_iff (pow_ne_zero _ h0) (pow_ne_zero _ h0)]
  constructor
  · intro h; exact_mod_cast congrArg (fun z : ℤ => (z : ℚ)) h
  · intro h; exact_mod_cast h

theorem val_add (n : ℕ) (hn : 2 ≤ n) (x y : ℤ × ℕ) :
    val n (nadAdd n x y) = val n x + val n y := by
  have h0 : (n : ℚ) ≠ 0 := by have : (2 : ℚ) ≤ n := by exact_mod_cast hn
                              linarith
  unfold val nadAdd
  simp only [pow_eq]
  push_cast
  rw [pow_add]
  field_simp

theorem val_neg (n : ℕ) (x : ℤ × ℕ) : val n (nadNeg x) = - val n x := by
  unfold val nadNeg; push_cast; ring

theorem val_cuntz (n : ℕ) (x : ℤ × ℕ) : val n (cuntzEndo x) = val n x / n := by
  unfold val cuntzEndo; rw [pow_succ]; ring

theorem mem_le (fs : List (ℤ × ℕ)) (x : ℤ × ℕ) (hx : x ∈ fs) : x.2 ≤ maxDenom fs := by
  induction fs with
  | nil => simp at hx
  | cons y rest ih =>
    simp only [maxDenom]
    rcases List.mem_cons.mp hx with rfl | h
    · exact Nat.le_max_left _ _
    · exact (ih h).trans (Nat.le_max_right _ _)

theorem lincomb_int (n : ℕ) (hn : 2 ≤ n) (fs : List (ℤ × ℕ)) :
    ∀ comb : List (ℤ × (ℤ × ℕ)), (∀ p ∈ comb, p.2 ∈ fs) →
      ∃ N : ℤ, val n (nadLinComb n comb) = (N : ℚ) / (n : ℚ) ^ maxDenom fs := by
  have h0 : (n : ℚ) ≠ 0 := by have : (2 : ℚ) ≤ n := by exact_mod_cast hn
                              linarith
  intro comb
  induction comb with
  | nil => intro _; exact ⟨0, by simp [nadLinComb, val]⟩
  | cons q rest ih =>
    intro h
    obtain ⟨N, hN⟩ := ih (fun p hp => h p (List.mem_cons_of_mem _ hp))
    have hle := mem_le fs q.2 (h q List.mem_cons_self)
    refine ⟨q.1 * q.2.1 * (n : ℤ) ^ (maxDenom fs - q.2.2) + N, ?_⟩
    simp only [nadLinComb]
    rw [val_add n hn, hN]
    unfold val
    push_cast
    have : (n : ℚ) ^ maxDenom fs = (n : ℚ) ^ q.2.2 * (n : ℚ) ^ (maxDenom fs - q.2.2) := by
      rw [← pow_add, Nat.add_sub_cancel' hle]
    rw [this]
    field_simp

end OMA.S_mo_298868.Aux

open OMA.S_mo_298868.Aux in
theorem OMA.solution : type_of% @OMA.S_mo_298868.main := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro M gens hgen a b
    obtain ⟨ca, hca1, hca2⟩ := hgen a
    obtain ⟨cb, hcb1, hcb2⟩ := hgen b
    exact ⟨ca, cb, hca1, hcb1, M.zero, by rw [hca2, hcb2]⟩
  · intro M n u hn hu
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    have hadd0 : ∀ x, M.add x M.zero = x := fun x => by rw [M.add_comm, M.zero_add]
    refine ⟨u, ?_⟩
    simp only
    rw [hadd0, M.zero_add, M.zero_add]
    exact hu
  · intro n y hn h
    have h0 : (n : ℚ) ≠ 1 := by have : (2 : ℚ) ≤ n := by exact_mod_cast hn
                                linarith
    have hn0 : (n : ℚ) ≠ 0 := by have : (2 : ℚ) ≤ n := by exact_mod_cast hn
                                 linarith
    rw [nadEq_iff n hn] at h ⊢
    rw [val_add n hn, val_neg, val_cuntz] at h
    have hv0 : val n (0, 0) = 0 := by simp [val]
    rw [hv0] at h ⊢
    have : val n y * ((n - 1) / n) = 0 := by rw [← h]; field_simp; ring
    rcases mul_eq_zero.mp this with h1 | h1
    · exact h1
    · exfalso
      rw [div_eq_zero_iff] at h1
      rcases h1 with h1 | h1
      · exact h0 (by linarith)
      · exact hn0 h1
  · intro n a k hn
    have hn0 : (n : ℚ) ≠ 0 := by have : (2 : ℚ) ≤ n := by exact_mod_cast hn
                                 linarith
    refine ⟨(-a * (∑ i ∈ Finset.range k, (n : ℤ) ^ i) * n, k), ?_⟩
    rw [nadEq_iff n hn, val_add n hn, val_add n hn, val_neg, val_neg, val_cuntz]
    unfold val
    have hg := geom_sum_mul (n : ℚ) k
    push_cast
    field_simp
    linear_combination (a : ℚ) * hg
  · intro n a hn
    have hn0 : (n : ℚ) ≠ 0 := by have : (2 : ℚ) ≤ n := by exact_mod_cast hn
                                 linarith
    constructor
    · rintro ⟨⟨b, j⟩, hy⟩
      rw [nadEq_iff n hn, val_add n hn, val_neg, val_cuntz] at hy
      unfold val at hy
      simp only [pow_zero, div_one] at hy
      have hq : (a : ℚ) * (n : ℚ) ^ j * n = b * (n - 1) := by
        rw [hy]; field_simp; ring
      have hz : a * (n : ℤ) ^ (j + 1) = b * ((n : ℤ) - 1) := by
        rw [pow_succ, ← mul_assoc]
        exact_mod_cast hq
      have hcop : IsCoprime ((n : ℤ) - 1) ((n : ℤ) ^ (j + 1)) := by
        apply IsCoprime.pow_right
        exact ⟨-1, 1, by ring⟩
      have hd : ((n : ℤ) - 1) ∣ a * (n : ℤ) ^ (j + 1) := ⟨b, by rw [hz]; ring⟩
      obtain ⟨q, hq⟩ := hcop.dvd_of_dvd_mul_right hd
      exact ⟨q, hq⟩
    · rintro ⟨q, rfl⟩
      refine ⟨(q * n, 0), ?_⟩
      rw [nadEq_iff n hn, val_add n hn, val_neg, val_cuntz]
      unfold val
      push_cast
      field_simp
      ring
  · intro n fs comb hn hcomb h
    have hn2 : (2 : ℚ) ≤ n := by exact_mod_cast hn
    have hn0 : (n : ℚ) ≠ 0 := by linarith
    obtain ⟨N, hN⟩ := lincomb_int n hn fs comb hcomb
    rw [nadEq_iff n hn, hN] at h
    unfold val at h
    simp only [Int.cast_one] at h
    rw [pow_succ] at h
    field_simp at h
    have h' : (1 : ℤ) = n * N := by exact_mod_cast h
    have : (2 : ℤ) ≤ n := by exact_mod_cast hn
    rcases lt_trichotomy N 0 with hN | hN | hN
    · nlinarith
    · subst hN; simp at h'
    · nlinarith
