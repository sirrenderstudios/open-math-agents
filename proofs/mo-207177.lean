-- Upstream: statements/mo-207177.lean (declaration OMA.S_mo_207177.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_207177
import Mathlib

open OMA.S_mo_207177

theorem OMA.solution : type_of% @OMA.S_mo_207177.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i m1 m2 p1 p2
    constructor
    · rintro ⟨l1, l2, h, h1, h2⟩
      refine ⟨by omega, ?_, ?_, ?_⟩ <;> push_cast [show i - 1 = l1 + l2 by omega] <;> omega
    · rintro ⟨hi, h1, h2, h3⟩
      have e : ((i - 1 : ℕ) : ℤ) = (i : ℤ) - 1 := by omega
      rw [e] at h1 h2 h3
      refine ⟨(max 0 (m1 - p1)).toNat, i - 1 - (max 0 (m1 - p1)).toNat, ?_, ?_, ?_⟩
      · have : (max 0 (m1 - p1)).toNat ≤ i - 1 := by omega
        omega
      · omega
      · have : (max 0 (m1 - p1)).toNat ≤ i - 1 := by omega
        push_cast [Nat.cast_sub this]
        omega
  · intro v m1 m2 n1 n2 h1 h2 ⟨r0, ri⟩
    refine ⟨fun p1 p2 hp => r0 p1 p2 (by omega), fun i p1 p2 hi ⟨l1, l2, h, a1, a2⟩ =>
      ri i p1 p2 hi ⟨l1, l2, h, by omega, by omega⟩⟩
  · intro v r m1 m2 hT hr
    refine ⟨fun p1 p2 hp => hT 0 p1 p2 (by push_cast; omega), fun i p1 p2 hi ⟨l1, l2, h, a1, a2⟩ =>
      hT i p1 p2 ?_⟩
    have : (i : ℤ) = l1 + l2 + 1 := by omega
    omega
  · intro a b m1 m2
    constructor
    · rintro ⟨_, ri⟩
      by_contra hc
      rcases not_and_or.mp hc with h | h
      · have := ri 2 (m1 - 1) (max m2 b) (by norm_num) ⟨1, 0, rfl, by push_cast; omega, by omega⟩
        simp only [p1p1ShiftVanishes] at this
        exact this (Or.inl ⟨by omega, le_max_right _ _⟩)
      · have := ri 2 (max m1 a) (m2 - 1) (by norm_num) ⟨0, 1, rfl, by omega, by push_cast; omega⟩
        simp only [p1p1ShiftVanishes] at this
        exact this (Or.inr ⟨le_max_right _ _, by omega⟩)
    · rintro ⟨ha, hb⟩
      refine ⟨fun p1 p2 _ => by simp [p1p1ShiftVanishes], fun i p1 p2 hi ⟨l1, l2, h, a1, a2⟩ => ?_⟩
      unfold p1p1ShiftVanishes
      split_ifs with h2 h3
      · subst h2
        have : (l1 = 0 ∧ l2 = 1) ∨ (l1 = 1 ∧ l2 = 0) := by omega
        rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> push_cast at a1 a2 <;> omega
      · subst h3
        intro hh
        have : l1 ≤ 1 ∨ (l1 = 2 ∧ l2 = 0) := by omega
        rcases this with h4 | ⟨rfl, rfl⟩
        · have : (l1 : ℤ) ≤ 1 := by exact_mod_cast h4
          omega
        · push_cast at a1 a2
          omega
