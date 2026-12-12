-- Upstream: statements/mo-223519.lean (declaration OMA.S_mo_223519.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_223519
import Mathlib

open OMA.S_mo_223519

theorem OMA.solution : type_of% @OMA.S_mo_223519.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x1 x2
    simp only [aHat1, aHat2, hirzebruchL1, hirzebruchL2]
    exact ⟨by ring, by ring, by ring, by ring⟩
  · norm_num
  · intro p1
    simp only [aHat1, hirzebruchL1]
    ring
  · intro ph0 ph4 p1 h0 hp h
    simp only [phStarAHat, phStarL, aHat1, hirzebruchL1, Prod.mk.injEq] at h
    have e : ph0 * p1 * (3 / 8) = 0 := by linear_combination -h.1
    exact mul_ne_zero (mul_ne_zero h0 hp) (by norm_num) e
  · refine ⟨by norm_num, ?_, ?_⟩ <;> simp only [hirzebruchL1, aHat1] <;> norm_num
  · have h2 : aHat1 (-48) = 2 := by simp only [aHat1]; norm_num
    refine ⟨h2, ?_, fun n => ?_⟩
    · simp only [phStarAHat, h2]; norm_num
    · rw [h2]
      exact ⟨by rw [← mul_pow]; norm_num, by positivity⟩
