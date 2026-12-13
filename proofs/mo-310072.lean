-- Upstream: statements/mo-310072.lean (declaration OMA.S_mo_310072.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_310072
import Mathlib

open OMA.S_mo_310072

theorem OMA.solution : type_of% @OMA.S_mo_310072.main := by
  intro V _ _ G _ g b hgb hdeg h3 h1
  have key : ∀ v, G.degree v = 3 * (if G.degree v = 3 then 1 else 0) + (if G.degree v = 1 then 1 else 0) := by
    intro v; rcases hdeg v with h | h <;> simp [h]
  have key2 : ∀ v : V, (1 : ℕ) = (if G.degree v = 3 then 1 else 0) + (if G.degree v = 1 then 1 else 0) := by
    intro v; rcases hdeg v with h | h <;> simp [h]
  have hs : ∑ v, G.degree v = 3 * (Finset.univ.filter (fun v : V => G.degree v = 3)).card +
      (Finset.univ.filter (fun v : V => G.degree v = 1)).card := by
    rw [Finset.sum_congr rfl (fun v _ => key v)]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole, Nat.cast_id]
  have hV : Fintype.card V = (Finset.univ.filter (fun v : V => G.degree v = 3)).card +
      (Finset.univ.filter (fun v : V => G.degree v = 1)).card := by
    rw [← Finset.card_univ, Finset.card_eq_sum_ones, Finset.sum_congr rfl (fun v _ => key2 v)]
    simp only [Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id]
  have hsum := G.sum_degrees_eq_twice_card_edges
  omega
