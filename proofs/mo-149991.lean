-- Upstream: statements/mo-149991.lean (declaration OMA.S_mo_149991.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_149991
import Mathlib

open OMA.S_mo_149991

namespace OMA.P_mo_149991

theorem sumUpTo_eq (F : Nat → Nat) (n : Nat) :
    sumUpTo F n = ∑ k ∈ Finset.range (n + 1), F k := by
  induction n with
  | zero => simp [sumUpTo]
  | succ n ih => rw [sumUpTo, ih, Finset.sum_range_succ _ (n + 1)]

theorem sumUpToZ_eq (F : Nat → Int) (n : Nat) :
    sumUpToZ F n = ∑ k ∈ Finset.range (n + 1), F k := by
  induction n with
  | zero => simp [sumUpToZ]
  | succ n ih => rw [sumUpToZ, ih, Finset.sum_range_succ _ (n + 1)]

theorem hasse_mul (p : Nat) (f : Nat → Nat) (n : Nat) :
    mulSeries p (hasseQ p) f n = f n % p := by
  unfold mulSeries
  rw [sumUpTo_eq, Finset.sum_eq_single 0]
  · simp only [hasseQ, if_true, Nat.sub_zero]
    rw [Nat.mod_mul_mod, one_mul]
  · intro b _ hb
    simp [hasseQ, hb]
  · intro h; simp at h

def Qseq (A H : ℕ → ℤ) (u : ℤ) : ℕ → ℤ
  | m => u * (H (m + 1) - ∑ i : Fin m, A (i + 2) * Qseq A H u (m - 1 - i))
decreasing_by have := i.isLt; omega

theorem Qseq_eq (A H : ℕ → ℤ) (u : ℤ) (m : ℕ) :
    Qseq A H u m = u * (H (m + 1) -
      ∑ i ∈ Finset.range m, A (i + 2) * Qseq A H u (m - 1 - i)) := by
  rw [Qseq, Fin.sum_univ_eq_sum_range (fun i => A (i + 2) * Qseq A H u (m - 1 - i)) m]

end OMA.P_mo_149991

open OMA.P_mo_149991 in
theorem OMA.solution : type_of% @OMA.S_mo_149991.main := by
  have P1 : ∀ (p : Nat), 0 < p → ∀ (f : Nat → Nat) (n : Nat),
      Up p (Vp p f) n = f n % p ∧
      mulSeries p (hasseQ p) f n = f n % p ∧
      Up p (mulSeries p (hasseQ p) f) n = Up p f n ∧
      thetaOp p (Vp p f) n = 0 ∧
      Up p (thetaOp p f) n = 0 := by
    intro p hp f n
    refine ⟨?_, hasse_mul p f n, ?_, ?_, ?_⟩
    · simp only [Up, Vp, Nat.mul_mod_right, if_true, Nat.mul_div_cancel_left n hp, Nat.mod_mod]
    · simp only [Up, hasse_mul, Nat.mod_mod]
    · unfold thetaOp Vp
      split_ifs with h
      · rw [Nat.mul_mod, h, zero_mul, Nat.zero_mod]
      · simp
    · unfold Up thetaOp
      rw [Nat.mod_mod, mul_assoc, Nat.mul_mod_right]
  refine ⟨P1, ?_, ?_, ?_⟩
  · intro p hp f g n
    unfold Up mulSeries
    rw [Nat.mod_mod, sumUpTo_eq, sumUpTo_eq]
    have hsum : ∑ k ∈ Finset.range (p * n + 1), f k * Vp p g (p * n - k) =
        ∑ j ∈ Finset.range (n + 1), f (p * j) * (g (n - j) % p) := by
      have hinj : Set.InjOn (fun j => p * j) (Finset.range (n + 1) : Set ℕ) := by
        intro a _ b _ h; exact Nat.eq_of_mul_eq_mul_left hp h
      have himg := Finset.sum_image (f := fun k => f k * Vp p g (p * n - k)) hinj
      have e2 : ∀ j ∈ Finset.range (n + 1),
          f (p * j) * Vp p g (p * n - p * j) = f (p * j) * (g (n - j) % p) := by
        intro j hj
        simp only [Finset.mem_range] at hj
        unfold Vp
        rw [← Nat.mul_sub, Nat.mul_mod_right, if_pos rfl, Nat.mul_div_cancel_left _ hp]
      rw [← Finset.sum_congr rfl e2, ← himg]
      symm
      apply Finset.sum_subset
      · intro k hk
        simp only [Finset.mem_image, Finset.mem_range] at hk ⊢
        obtain ⟨j, hj, rfl⟩ := hk
        have : p * j ≤ p * n := Nat.mul_le_mul_left p (by omega)
        omega
      · intro k hk hnot
        simp only [Finset.mem_image, Finset.mem_range, not_exists, not_and] at hk hnot
        unfold Vp
        rw [if_neg, mul_zero]
        intro hmod
        have h1 : p ∣ p * n - k := Nat.dvd_of_mod_eq_zero hmod
        have h2 : p ∣ k := by
          have h3 := Nat.dvd_sub (dvd_mul_right p n) h1
          rwa [Nat.sub_sub_self (by omega)] at h3
        obtain ⟨j, rfl⟩ := h2
        apply hnot j _ rfl
        by_contra hj
        push Not at hj
        have : p * (n + 1) ≤ p * j := Nat.mul_le_mul_left p (by omega)
        rw [Nat.mul_succ] at this
        omega
    rw [hsum, Finset.sum_nat_mod]
    conv_rhs => rw [Finset.sum_nat_mod]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    conv_rhs => rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  · intro p hp f df n
    rw [(P1 p hp f n).2.2.1]
  · intro p hp A H hA0 ⟨u, hu⟩
    constructor
    · rintro ⟨Q, hQ⟩
      have := hQ 0
      unfold mulSeriesZ at this
      rw [sumUpToZ_eq] at this
      simp only [zero_add, Finset.sum_range_one, Nat.sub_zero] at this
      rw [← this, Int.mul_emod, hA0, zero_mul, Int.zero_emod]
    · intro hH0
      refine ⟨Qseq A H u, ?_⟩
      intro n
      unfold mulSeriesZ
      rw [sumUpToZ_eq]
      cases n with
      | zero =>
        simp only [zero_add, Finset.sum_range_one, Nat.sub_zero]
        rw [hH0, Int.mul_emod, hA0, zero_mul, Int.zero_emod]
      | succ m =>
        rw [Finset.sum_range_succ', Finset.sum_range_succ']
        have e : ∀ i ∈ Finset.range m, A (i + 1 + 1) * Qseq A H u (m + 1 - (i + 1 + 1)) =
            A (i + 2) * Qseq A H u (m - 1 - i) := by
          intro i hi
          congr 2; omega
        rw [Finset.sum_congr rfl e]
        simp only [Nat.sub_zero, zero_add, Nat.add_sub_cancel]
        set R := ∑ i ∈ Finset.range m, A (i + 2) * Qseq A H u (m - 1 - i)
        have hq : Qseq A H u m = u * (H (m + 1) - R) := Qseq_eq A H u m
        rw [hq]
        change Int.ModEq (p : ℤ) _ _
        apply Int.ModEq.symm
        rw [Int.modEq_iff_dvd]
        have h0 : (p : ℤ) ∣ A 0 := Int.dvd_of_emod_eq_zero hA0
        have h1 : (p : ℤ) ∣ u * A 1 - 1 := (Int.ModEq.dvd hu.symm)
        have : R + A 1 * (u * (H (m + 1) - R)) + A 0 * Qseq A H u (m + 1) - H (m + 1) =
            (u * A 1 - 1) * (H (m + 1) - R) + A 0 * Qseq A H u (m + 1) := by ring
        rw [this]
        exact dvd_add (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_left h0 _)
