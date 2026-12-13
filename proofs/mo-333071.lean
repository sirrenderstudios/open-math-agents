-- Upstream: statements/mo-333071.lean (declaration OMA.S_mo_333071.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_333071
import Mathlib

open OMA.S_mo_333071

theorem OMA.solution : type_of% @OMA.S_mo_333071.main := by
  have key : ∀ (α β : ℝ) (m n : ℤ), diracEig α β m n = 0 ↔ ((m : ℝ) + α = 0 ∧ (n : ℝ) + β = 0) := by
    intro α β m n
    have hc : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    unfold diracEig
    rw [mul_eq_zero, or_iff_right hc]
    constructor
    · intro h
      have h1 := congrArg Complex.re h
      have h2 := congrArg Complex.im h
      simp at h1 h2
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      apply Complex.ext <;> simp [h1, h2]
  have nh : ∀ k : ℤ, (k : ℝ) + 1 / 2 ≠ 0 := by
    intro k hk
    have h3 : ((2 * k + 1 : ℤ) : ℝ) = 0 := by push_cast; linarith
    have h4 : (2 * k + 1 : ℤ) = 0 := by exact_mod_cast h3
    omega
  intro α β hα hβ
  refine ⟨⟨fun ⟨m, n, h⟩ => ?_, fun ⟨ha, hb⟩ => ⟨0, 0, by rw [key]; simp [ha, hb]⟩⟩, fun m n => by rw [key]; simp⟩
  rw [key] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_⟩
  · rcases hα with ha | ha
    · exact ha
    · rw [ha] at h1; exact absurd h1 (nh m)
  · rcases hβ with hb | hb
    · exact hb
    · rw [hb] at h2; exact absurd h2 (nh n)
