-- Upstream: statements/mo-122724.lean (declaration OMA.S_mo_122724.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_122724
import Mathlib

open OMA.S_mo_122724

theorem OMA.solution : type_of% @OMA.S_mo_122724.main := by
  have hs : ∀ n, signPow n = (-1 : ℤ) ^ n := by
    intro n
    rcases Nat.even_or_odd n with h | h
    · simp [signPow, Nat.even_iff.mp h, h.neg_one_pow]
    · simp [signPow, Nat.odd_iff.mp h, h.neg_one_pow]
  have hsq : ∀ m, (-1 : ℤ) ^ m * (-1) ^ m = 1 := by
    intro m; rw [← mul_pow]; simp
  have hrefl : ∀ d m, m ≤ 2 * d → (-1 : ℤ) ^ (2 * d - m) = (-1) ^ m := by
    intro d m hm
    have e : (-1 : ℤ) ^ (2 * d - m) * (-1) ^ m = 1 := by
      rw [← pow_add, Nat.sub_add_cancel hm, pow_mul]; simp
    calc (-1 : ℤ) ^ (2 * d - m) = (-1 : ℤ) ^ (2 * d - m) * ((-1) ^ m * (-1) ^ m) := by
          rw [hsq, mul_one]
      _ = (-1) ^ m := by rw [← mul_assoc, e, one_mul]
  have hsum : ∀ (F : ℕ → ℤ) n, sumUpTo F n = ∑ j ∈ Finset.range (n + 1), F j := by
    intro F n
    induction n with
    | zero => simp [sumUpTo]
    | succ n ih => rw [sumUpTo, ih, Finset.sum_range_succ _ (n + 1)]
  have hpair : ∀ w (p q : ℕ → ℤ), periodPairing w p q =
      ∑ j ∈ Finset.range (w + 1), (-1 : ℤ) ^ j * p j * q (w - j) := by
    intro w p q
    rw [periodPairing, hsum]
    simp only [hs]
  have hscale : ∀ (w : Nat) (c1 c2 : Int) (p q : Nat → Int),
      periodPairing w (fun m => c1 * p m) (fun m => c2 * q m) = c1 * c2 * periodPairing w p q := by
    intro w c1 c2 p q
    rw [hpair, hpair, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hsymm : ∀ (d : Nat) (p q : Nat → Int),
      periodPairing (2 * d) p q = periodPairing (2 * d) q p := by
    intro d p q
    rw [hpair, hpair, ← Finset.sum_range_reflect]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' : j ≤ 2 * d := by simp at hj; omega
    have e1 : 2 * d + 1 - 1 - j = 2 * d - j := by omega
    have e2 : 2 * d - (2 * d - j) = j := by omega
    rw [e1, e2, hrefl d j hj']
    ring
  have hconj : ∀ (d : Nat) (p q : Nat → Int),
      periodPairing (2 * d) (actConj p) (actConj q) = periodPairing (2 * d) p q := by
    intro d p q
    rw [hpair, hpair]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' : j ≤ 2 * d := by simp at hj; omega
    simp only [actConj, hs]
    rw [hrefl d j hj']
    linear_combination ((-1 : ℤ) ^ j * p j * q (2 * d - j)) * hsq j
  refine ⟨?_, ?_, ⟨?_, hscale⟩, ?_⟩
  · intro d p m
    refine ⟨?_, ?_, ?_⟩
    · intro hm
      have e2 : 2 * d - (2 * d - m) = m := by omega
      simp only [actS, if_pos hm, if_pos (Nat.sub_le (2 * d) m), e2, hs]
      rw [hrefl d m hm, ← mul_assoc, hsq, one_mul]
    · simp only [actConj, hs]
      rw [← mul_assoc, hsq, one_mul]
    · simp only [actS, actConj, hs]
      split_ifs with hm
      · rw [hrefl d m hm]
      · simp
  · intro d p m
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [evenPart, oddPart]; ring
    · simp only [evenPart, actConj, hs]
      linear_combination (p m) * hsq m
    · simp only [oddPart, actConj, hs]
      linear_combination (-(p m)) * hsq m
    · intro h; simp [evenPart, actConj, signPow, h]
    · intro h; simp [oddPart, actConj, signPow, h]
    · intro hp
      have h := hp m
      simp only [actS] at h ⊢
      simp only [evenPart, oddPart, actConj, hs] at h ⊢
      split_ifs at h ⊢ with hm
      · rw [hrefl d m hm] at h ⊢
        constructor
        · linear_combination (1 + (-1 : ℤ) ^ m) * h
        · linear_combination (1 - (-1 : ℤ) ^ m) * h
      · constructor
        · linear_combination (1 + (-1 : ℤ) ^ m) * h
        · linear_combination (1 - (-1 : ℤ) ^ m) * h
  · intro d p q
    have hS : periodPairing (2 * d) (actS (2 * d) p) (actS (2 * d) q) =
        periodPairing (2 * d) p q := by
      rw [hpair, ← Finset.sum_range_reflect, hpair]
      apply Finset.sum_congr rfl
      intro j hj
      have hj' : j ≤ 2 * d := by simp at hj; omega
      have e1 : 2 * d + 1 - 1 - j = 2 * d - j := by omega
      have e2 : 2 * d - (2 * d - j) = j := by omega
      rw [e1, e2]
      simp only [actS, if_pos hj', if_pos (Nat.sub_le (2 * d) j), e2, hs]
      rw [hrefl d j hj']
      linear_combination ((-1 : ℤ) ^ j * p j * q (2 * d - j)) * hsq j
    refine ⟨hsymm d p q, hS, hconj d p q, ?_⟩
    intro hp hq
    have h1 := hconj d p q
    have e1 : actConj p = p := funext hp
    have e2 : actConj q = fun m => (-1) * q m := by funext m; rw [hq]; ring
    rw [e1, e2] at h1
    have e3 : periodPairing (2 * d) p (fun m => (-1) * q m) =
        periodPairing (2 * d) (fun m => 1 * p m) (fun m => (-1) * q m) := by
      simp only [one_mul]
    rw [e3, hscale] at h1
    linarith
  · intro d p
    have e : 2 * d - d = d := by omega
    have hle : d ≤ 2 * d := by omega
    simp only [actS, if_pos hle, e]
    refine ⟨fun h h0 => ?_, fun h => ?_⟩
    · simp [signPow, h] at h0
      linarith
    · simp [signPow, h]
