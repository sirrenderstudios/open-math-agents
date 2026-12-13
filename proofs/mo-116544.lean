-- Upstream: statements/mo-116544.lean (declaration OMA.S_mo_116544.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_116544
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_116544.main := by
  intro φ h0 h1 hf hm
  have hp : ∀ n, φ n (2 ^ n) := fun n => by
    induction n with
    | zero => exact h0
    | succ n ih => simpa [pow_succ] using hm _ _ _ _ ih h1
  have e : ∀ x y, φ x y ↔ y = 2 ^ x :=
    fun x y => ⟨fun h => hf _ _ _ h (hp x), fun h => h ▸ hp x⟩
  refine ⟨e, fun x₁ x₂ y₁ y₂ h a b => ?_⟩
  rw [(e _ _).1 a, (e _ _).1 b]
  exact Nat.pow_le_pow_right two_pos h
