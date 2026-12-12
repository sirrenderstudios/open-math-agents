-- Upstream: statements/mo-435049.lean (declaration OMA.S_mo_435049.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_435049
import Mathlib

open OMA.S_mo_435049

theorem OMA.solution : type_of% @OMA.S_mo_435049.main := by
  intro n c v p hn hc hv hp h
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : 0 < (n : ℝ) - 1 := by linarith
  have hn2 : 0 < (n : ℝ) - 2 := by linarith
  set a := (n : ℝ) / ((n : ℝ) - 1) with ha
  set b := ((n : ℝ) - 1) / ((n : ℝ) - 2) with hb
  set Q := c * (2 * (n : ℝ)) ^ a / (2 * ((n : ℝ) - 1)) with hQ
  have h1 := h (2 * v * ((n : ℝ) - 1) / p) (by positivity)
  have e : 2 * v + 2 * v * ((n : ℝ) - 1) / p * p = 2 * n * v := by
    field_simp
    ring
  rw [e, Real.mul_rpow (by positivity) hv.le] at h1
  have hva : 0 < v ^ a := Real.rpow_pos_of_pos hv a
  have key : v ^ (2 - a) ≤ Q * p := by
    rw [Real.rpow_sub hv, Real.rpow_two, div_le_iff₀ hva]
    calc v ^ 2 = (2 * v * ((n : ℝ) - 1) / p * v) * (p / (2 * ((n : ℝ) - 1))) := by
          field_simp
      _ ≤ (c * ((2 * (n : ℝ)) ^ a * v ^ a)) * (p / (2 * ((n : ℝ) - 1))) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = Q * p * v ^ a := by
          rw [hQ]
          ring
  have hab : (2 - a) * b = 1 := by
    rw [ha, hb]
    field_simp
    ring
  have hQ0 : 0 ≤ Q := by positivity
  calc v = (v ^ (2 - a)) ^ b := by rw [← Real.rpow_mul hv.le, hab, Real.rpow_one]
    _ ≤ (Q * p) ^ b := Real.rpow_le_rpow (by positivity) key (by positivity)
    _ = Q ^ b * p ^ b := Real.mul_rpow hQ0 hp.le
