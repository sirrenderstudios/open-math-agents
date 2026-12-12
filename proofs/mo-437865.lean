-- Upstream: statements/mo-437865.lean (declaration OMA.S_mo_437865.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_437865
import Mathlib

open OMA.S_mo_437865

theorem OMA.solution : type_of% @OMA.S_mo_437865.main := by
  refine ⟨fun f l r hlr => Finset.sum_Ico_eq_sub _ hlr, ?_⟩
  intro N f β
  refine ⟨Tuple.sort β, Tuple.monotone_sort β, ?_⟩
  intro γ
  have hmono : Monotone (β ∘ Tuple.sort β) := Tuple.monotone_sort β
  set σ := Tuple.sort β with hσ
  set S : Finset (Fin N) := Finset.univ.filter (fun j : Fin N => β (σ j) ≤ γ) with hS
  have hk : ∀ j : Fin N, β (σ j) ≤ γ ↔ (j : ℕ) < S.card := by
    intro j
    constructor
    · intro hj
      have hsub : Finset.Iic j ⊆ S := by
        intro i hi
        rw [Finset.mem_Iic] at hi
        simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and]
        exact (hmono hi).trans hj
      have := Finset.card_le_card hsub
      rw [Fin.card_Iic] at this
      omega
    · intro hj
      by_contra hn
      have hsub : S ⊆ Finset.Iio j := by
        intro i hi
        simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        rw [Finset.mem_Iio]
        by_contra hij
        exact hn ((hmono (not_lt.mp hij)).trans hi)
      have := Finset.card_le_card hsub
      rw [Fin.card_Iio] at this
      omega
  refine ⟨S.card, (Finset.card_le_univ _).trans (by simp), hk, ?_⟩
  simp only [Finset.sum_filter]
  rw [← Equiv.sum_comp σ]
  exact Finset.sum_congr rfl (fun j _ => by simp only [hk j])
