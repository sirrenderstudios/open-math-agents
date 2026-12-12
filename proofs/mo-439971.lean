-- Upstream: statements/mo-439971.lean (declaration OMA.S_mo_439971.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_439971
import Mathlib

open OMA.S_mo_439971

theorem OMA.solution : type_of% @OMA.S_mo_439971.main := by
  intro F
  have meet : ∀ p q : Mathias F, p.stem = q.stem →
      ∃ r : Mathias F, mathiasLe r p ∧ mathiasLe r q := by
    intro p q h
    refine ⟨⟨p.stem, p.reservoir ∩ q.reservoir, F.inter_mem p.mem_filter q.mem_filter,
      fun a ha b hb => p.above a ha b hb.1⟩, ⟨subset_rfl, Set.inter_subset_left,
        fun a ha hna => absurd ha hna⟩, ⟨by rw [h], Set.inter_subset_right,
        fun a ha hna => absurd (h ▸ ha) hna⟩⟩
  refine ⟨⟨Finset ℕ, inferInstance, fun s => {p | p.stem = s}, fun p => ⟨p.stem, rfl⟩, ?_⟩, ?_⟩
  · intro s A hA
    rcases A.eq_empty_or_nonempty with rfl | ⟨p0, hp0⟩
    · exact ⟨⟨∅, Set.univ, Filter.univ_mem, by simp⟩, by simp⟩
    · refine ⟨⟨s, ⋂ p ∈ A, p.reservoir, (Filter.biInter_finset_mem A).mpr fun p _ => p.mem_filter,
        ?_⟩, ?_⟩
      · intro a ha b hb
        have hb' := Set.mem_iInter₂.mp hb p0 hp0
        have h0 : p0.stem = s := hA p0 hp0
        exact p0.above a (by rw [h0]; exact ha) b hb'
      · intro p hp
        have hps : p.stem = s := hA p hp
        refine ⟨by rw [hps], Set.biInter_subset_of_mem hp, fun a ha hna => ?_⟩
        exact absurd (by rw [hps]; exact ha) hna
  · intro S hS
    refine Set.MapsTo.countable_of_injOn (f := (Mathias.stem : Mathias F → Finset ℕ))
      (t := Set.univ) (fun _ _ => Set.mem_univ _) ?_ Set.countable_univ
    intro p hp q hq h
    by_contra hne
    exact hS p hp q hq hne (meet p q h)
