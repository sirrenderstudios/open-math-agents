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
      simp only [h, h', if_true]
      subst hm
      push_cast
      ring
    · have h' : ¬ m + n = 0 := by omega
      simp [h, h']
  · intro n m k
    unfold virasoroCocycle
    by_cases h : n + m + k = 0
    · have hk : k = -n - m := by omega
      subst hk
      have e1 : n + m + (-n - m) = 0 := by ring
      have e2 : m + (-n - m) + n = 0 := by ring
      have e3 : -n - m + n + m = 0 := by ring
      simp only [e1, e2, e3, if_true]
      push_cast
      ring
    · have e2 : ¬ m + k + n = 0 := by omega
      have e3 : ¬ k + n + m = 0 := by omega
      simp [h, e2, e3]
