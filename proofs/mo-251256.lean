-- Upstream: statements/mo-251256.lean (declaration OMA.S_mo_251256.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_251256
import Mathlib

open OMA.S_mo_251256

theorem OMA.solution : type_of% @OMA.S_mo_251256.main := by
  intro d c lam s hd hc hlam hs
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hσ : 0 < s.re := by have := div_pos hdpos two_pos; linarith
  have hp : 1 < 2 * s.re / d := by rw [lt_div_iff₀ hdpos]; linarith
  have hpos : ∀ n : ℕ, 0 < lam n := fun n => lt_of_lt_of_le (by positivity) (hlam n)
  have hnorm : ∀ n : ℕ, ‖(lam n : ℂ) ^ (-s)‖ = lam n ^ (-s.re) := fun n => by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (hpos n)]
    simp
  have hbase : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-(2 * s.re / d))) := by
    have := (summable_nat_add_iff 1).2
      (Real.summable_nat_rpow.2 (by linarith : -(2 * s.re / d) < -1))
    simpa using this
  have h1 : Summable (fun n : ℕ => ‖(lam n : ℂ) ^ (-s)‖) := by
    refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
      (hbase.mul_left (c ^ (-s.re)))
    rw [hnorm n]
    calc lam n ^ (-s.re) ≤ (c * ((n : ℝ) + 1) ^ ((2 : ℝ) / d)) ^ (-s.re) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) (hlam n) (by linarith)
      _ = c ^ (-s.re) * ((n : ℝ) + 1) ^ (-(2 * s.re / d)) := by
          rw [Real.mul_rpow hc.le (by positivity), ← Real.rpow_mul (by positivity)]
          congr 2
          ring
  exact ⟨h1, h1.of_norm⟩
