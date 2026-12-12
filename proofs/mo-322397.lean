-- Upstream: statements/mo-322397.lean (declaration OMA.S_mo_322397.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_322397
import Mathlib

open OMA.S_mo_322397


theorem OMA.solution : type_of% @OMA.S_mo_322397.main := by
  classical
  intro E A f hsep
  have nn : ∀ j k, 0 ≤ sepDist f hsep j k := by
    intro j k
    unfold sepDist
    split_ifs
    · exact le_rfl
    · positivity
  have pos : ∀ j k (h : j ≠ k),
      sepDist f hsep j k = 1 / ((Nat.find (hsep j k h) : ℝ) + 1) := by
    intro j k h
    unfold sepDist
    rw [dif_neg h]
  have mono : ∀ a b : ℕ, a ≤ b → 1 / ((b : ℝ) + 1) ≤ 1 / ((a : ℝ) + 1) := by
    intro a b h
    have : (a : ℝ) ≤ b := by exact_mod_cast h
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have self : ∀ j, sepDist f hsep j j = 0 := by
    intro j
    unfold sepDist
    simp
  refine ⟨nn, ?_, ?_, ?_⟩
  · intro j k
    constructor
    · intro h
      by_contra hne
      rw [pos j k hne] at h
      have : (0 : ℝ) < 1 / ((Nat.find (hsep j k hne) : ℝ) + 1) := by positivity
      linarith
    · intro h
      subst h
      exact self j
  · intro j k
    by_cases h : j = k
    · subst h
      rfl
    · have h' : k ≠ j := Ne.symm h
      rw [pos j k h, pos k j h']
      have e : Nat.find (hsep j k h) = Nat.find (hsep k j h') := by
        apply le_antisymm
        · exact Nat.find_min' _ (Ne.symm (Nat.find_spec (hsep k j h')))
        · exact Nat.find_min' _ (Ne.symm (Nat.find_spec (hsep j k h)))
      rw [e]
  · intro j k l
    by_cases hjl : j = l
    · subst hjl
      rw [self j]
      exact le_max_of_le_left (nn j k)
    by_cases hjk : j = k
    · subst hjk
      exact le_max_right _ _
    by_cases hkl : k = l
    · subst hkl
      exact le_max_left _ _
    rw [pos j l hjl, pos j k hjk, pos k l hkl]
    have hmin : min (Nat.find (hsep j k hjk)) (Nat.find (hsep k l hkl)) ≤ Nat.find (hsep j l hjl) := by
      by_contra hlt
      push Not at hlt
      have h1 := Nat.find_min (hsep j k hjk) (lt_of_lt_of_le hlt (min_le_left _ _))
      have h2 := Nat.find_min (hsep k l hkl) (lt_of_lt_of_le hlt (min_le_right _ _))
      have h3 := Nat.find_spec (hsep j l hjl)
      push Not at h1 h2
      exact h3 (h1.trans h2)
    rcases le_total (Nat.find (hsep j k hjk)) (Nat.find (hsep k l hkl)) with hle | hle
    · rw [min_eq_left hle] at hmin
      exact le_max_of_le_left (mono _ _ hmin)
    · rw [min_eq_right hle] at hmin
      exact le_max_of_le_right (mono _ _ hmin)
