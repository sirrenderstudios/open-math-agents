-- Upstream: statements/mo-327547.lean (declaration OMA.S_mo_327547.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_327547
import Mathlib

open OMA.S_mo_327547

theorem OMA.solution : type_of% @OMA.S_mo_327547.main := by
  have hbz : ∀ n k : Nat, n < k → binom n k = 0 := by
    intro n
    induction n with
    | zero => intro k hk; obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩; rfl
    | succ n ih =>
      intro k hk
      obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      simp only [binom, ih k (by omega), ih (k + 1) (by omega)]
  have hbs : ∀ n : Nat, binom n (n + 1) = 0 := fun n => hbz n (n + 1) (by omega)
  have hb : ∀ n : Nat, binom n n = 1 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp only [binom, ih, hbs]
  refine ⟨?_, ?_, ?_⟩
  · intro A B
    refine ⟨?_, ?_, ?_⟩
    · simp only [weierDelta, weierC4, weierC6]; ring
    · simp only [weierC4, weierC6]; omega
    · simp only [weierC4, weierDelta]
      constructor
      · rintro ⟨h1, h2⟩
        have hA : A = 0 := by omega
        subst hA
        have : B ^ 2 = 0 := by nlinarith
        exact ⟨rfl, pow_eq_zero_iff (by norm_num) |>.mp this⟩
      · rintro ⟨rfl, rfl⟩; norm_num
  · intro m x
    induction m with
    | zero => simp [gaSeries, gmSeries]
    | succ m ih =>
      obtain ⟨h1, h2⟩ := ih
      refine ⟨?_, ?_⟩
      · simp only [gaSeries, h1]; push_cast; ring
      · have : 1 + gmSeries (m + 1) x = (1 + gmSeries m x) * (1 + x) := by
          simp only [gmSeries]; ring
        rw [this, h2]; ring
  · intro p hp
    refine ⟨⟨1, le_refl _, ?_⟩, ?_⟩
    · simp only [gmPSeriesCoeff, pow_one, hb, if_neg (show p ≠ 0 by omega)]
      intro h
      have := Int.le_of_dvd (by norm_num) h
      omega
    · rintro ⟨k, hk, h⟩
      apply h
      have : p ^ k ≠ 1 := by
        intro h1
        have := (Nat.pow_eq_one.mp h1)
        omega
      simp only [gaPSeriesCoeff, if_neg this]
      exact dvd_zero _
