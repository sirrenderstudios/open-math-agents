-- Upstream: statements/mo-424726.lean (declaration OMA.S_mo_424726.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_424726
import Mathlib

open OMA.S_mo_424726

theorem OMA.solution : type_of% @OMA.S_mo_424726.main := by
  have P1 : ∀ r s : ℝ, 0 ≤ r → r < s → EventuallyLt (beattyFn r) (beattyFn s) := by
    intro r s hr hrs
    refine ⟨⌈1 / (s - r)⌉₊, fun n hn => ?_⟩
    unfold beattyFn
    have hpos : 0 < s - r := by linarith
    have h1 : 1 / (s - r) < n := lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast hn)
    have h2 : 1 < (s - r) * n := by rwa [div_lt_iff₀ hpos, mul_comm] at h1
    have h3 : r * n + 1 ≤ s * n := by nlinarith
    have h4 : 0 ≤ r * (n : ℝ) := by positivity
    calc ⌊r * (n : ℝ)⌋₊ < ⌊r * (n : ℝ)⌋₊ + 1 := Nat.lt_succ_self _
      _ = ⌊r * (n : ℝ) + 1⌋₊ := (Nat.floor_add_one h4).symm
      _ ≤ ⌊s * (n : ℝ)⌋₊ := Nat.floor_le_floor h3
  refine ⟨P1, fun r s hr hs h => ?_⟩
  rcases lt_trichotomy r s with hlt | heq | hgt
  · obtain ⟨N, hN⟩ := P1 r s hr hlt
    have := hN (N + 1) (by omega)
    rw [h] at this
    exact absurd this (lt_irrefl _)
  · exact heq
  · obtain ⟨N, hN⟩ := P1 s r hs hgt
    have := hN (N + 1) (by omega)
    rw [h] at this
    exact absurd this (lt_irrefl _)
