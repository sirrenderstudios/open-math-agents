-- Upstream: statements/mo-383157.lean (declaration OMA.S_mo_383157.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_383157
import Mathlib

open OMA.S_mo_383157

theorem OMA.solution : type_of% @OMA.S_mo_383157.main := by
  constructor
  · intro n m
    unfold virasoroCocycle
    by_cases h : n + m = 0
    · have h' : m + n = 0 := by omega
      have hm : m = -n := by omega
      rw [if_pos h, if_pos h']
      have : (m : ℚ) = -n := by exact_mod_cast hm
      rw [this]; ring
    · have h' : ¬ (m + n = 0) := by omega
      rw [if_neg h, if_neg h']; simp
  · intro n m k
    unfold virasoroCocycle
    by_cases h : n + m + k = 0
    · have h2 : m + k + n = 0 := by omega
      have h3 : k + n + m = 0 := by omega
      have h1 : n + m + k = 0 := h
      rw [if_pos (show n + m + k = 0 from h1), if_pos h2, if_pos h3]
      have hk : (k : ℚ) = -n - m := by
        have : k = -n - m := by omega
        exact_mod_cast this
      push_cast
      rw [hk]; ring
    · have h2 : ¬ (m + k + n = 0) := by omega
      have h3 : ¬ (k + n + m = 0) := by omega
      rw [if_neg h, if_neg h2, if_neg h3]; simp
