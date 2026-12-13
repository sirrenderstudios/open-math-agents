-- Upstream: statements/mo-361594.lean (declaration OMA.S_mo_361594.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_361594
import Mathlib

open OMA.S_mo_361594

theorem OMA.solution : type_of% @OMA.S_mo_361594.main := by
  intro n
  refine ⟨fun A => ⟨?_, ?_⟩, fun U => ⟨?_, ?_⟩⟩
  · intro x hx y hxy
    simp only [upClosure, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    obtain ⟨a, ha, hax⟩ := hx
    exact ⟨a, ha, hax.trans hxy⟩
  · ext x
    simp only [minElts, upClosure, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨a, ha, hax⟩, hmin⟩
      have := hmin a ⟨a, ha, subset_rfl⟩ hax
      rwa [← this]
    · intro hx
      refine ⟨⟨x, hx, subset_rfl⟩, ?_⟩
      rintro y ⟨a, ha, hay⟩ hyx
      have := A.2 a ha x hx (hay.trans hyx)
      subst this
      exact subset_antisymm hyx hay
  · intro x hx y hy hxy
    simp only [minElts, Finset.mem_filter] at hx hy
    exact hy.2 x hx.1 hxy
  · ext y
    simp only [minElts, upClosure, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, ⟨hxU, _⟩, hxy⟩
      exact U.2 x hxU y hxy
    · intro hy
      obtain ⟨x, hx, hmin⟩ := Finset.exists_min_image (U.1.filter (· ⊆ y)) Finset.card
        ⟨y, by simp [hy]⟩
      rw [Finset.mem_filter] at hx
      refine ⟨x, ⟨hx.1, fun z hz hzx => ?_⟩, hx.2⟩
      exact Finset.eq_of_subset_of_card_le hzx (hmin z (by simp [hz, hzx.trans hx.2]))
