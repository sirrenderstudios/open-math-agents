-- Upstream: statements/mo-247377.lean (declaration OMA.S_mo_247377.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_247377
import Mathlib

open OMA.S_mo_247377

theorem OMA.solution : type_of% @OMA.S_mo_247377.main := by
  have h1 : ∀ n x : ℕ, fFin n x = x + n := by
    intro n x
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [fFin] at ih ⊢
      rw [Function.iterate_succ_apply', ih, f0]; omega
  have h2 : ∀ x : ℕ, fOmega x = 2 * x := by intro x; simp only [fOmega, h1]; omega
  have h3 : ∀ n x : ℕ, fOmegaAdd n x = 2 ^ n * x := by
    intro n x
    induction n with
    | zero => simp [fOmegaAdd]
    | succ n ih =>
      simp only [fOmegaAdd] at ih ⊢
      rw [Function.iterate_succ_apply', ih, h2]; ring
  have h4 : ∀ x : ℕ, fOmegaTwo x = 2 ^ x * x := fun x => h3 x x
  refine ⟨h1, h2, h3, h4, fun n a b h => by rw [h1, h1]; omega, fun a b h => by rw [h2, h2]; omega,
    fun n a b h => ?_, fun a b h => ?_⟩
  · rw [h3, h3]
    have : 0 < 2 ^ n := by positivity
    nlinarith
  rw [h4, h4]
  have hb : 0 < 2 ^ b := by positivity
  calc 2 ^ a * a ≤ 2 ^ b * a := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) h.le)
    _ < 2 ^ b * b := by nlinarith
