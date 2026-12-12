-- Upstream: statements/mo-93135.lean (declaration OMA.S_mo_93135.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_93135
import Mathlib

open OMA.S_mo_93135

theorem OMA.solution : type_of% @OMA.S_mo_93135.main := by
  intro V _ _ _ Γ A _ _ d hd hreg hA
  have hsum : ∑ v, A.degree v = 2 * A.edgeFinset.card := SimpleGraph.sum_degrees_eq_twice_card_edges A
  have hsumΓ : ∑ v, Γ.degree v = 2 * Γ.edgeFinset.card := SimpleGraph.sum_degrees_eq_twice_card_edges Γ
  have hΓ : 2 * Γ.edgeFinset.card = Fintype.card V * d := by rw [← hsumΓ]; simp [hreg]
  have hΓ' : (2:ℝ) * Γ.edgeFinset.card = Fintype.card V * d := by exact_mod_cast hΓ
  have hcard : (0:ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hdR : (0:ℝ) < d := by exact_mod_cast hd
  have hE : (0:ℝ) < Γ.edgeFinset.card := by nlinarith
  simp only [hreg]
  rw [← Finset.sum_div, ← Nat.cast_sum, hsum]
  push_cast
  field_simp
  nlinarith [hΓ']
