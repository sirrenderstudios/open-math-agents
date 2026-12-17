-- Upstream: statements/mo-278414.lean (declaration OMA.S_mo_278414.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_278414
import Mathlib

open OMA.S_mo_278414

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_278414.main) := by
  rintro ⟨rec, h⟩
  have hc : ∀ n : ℕ, (1 : ℂ) ≠ -(n : ℂ) := by
    intro n hn
    have := congrArg Complex.re hn
    simp at this
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  let r1 : Roots := ⟨2, 1, 0, by norm_num, by norm_num⟩
  let r2 : Roots := ⟨3, 1, 0, by norm_num, by norm_num⟩
  have e1 := h (1 / 2) (1 / 2) 1 r1 hc rfl
  have e2 := h (1 / 2) (1 / 2) 1 r2 hc rfl
  have := congrArg Roots.e₁ (e1.symm.trans e2)
  norm_num [r1, r2] at this
