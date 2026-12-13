-- Upstream: statements/mo-456892.lean (declaration OMA.S_mo_456892.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_456892
import Mathlib

open OMA.S_mo_456892

theorem OMA.solution : type_of% @OMA.S_mo_456892.main := by
  intro S ℬ hne hinter
  have hgen : ∀ U : Set S, U ∈ Filter.generate ℬ ↔ ∃ B ∈ ℬ, B ⊆ U := by
    intro U
    rw [Filter.mem_generate_iff]
    constructor
    · rintro ⟨t, hts, htf, hsub⟩
      have key : ∀ t : Set (Set S), t ⊆ ℬ → t.Finite → ∃ B ∈ ℬ, B ⊆ ⋂₀ t := by
        intro t hts htf
        induction t, htf using Set.Finite.induction_on with
        | empty =>
          obtain ⟨B, hB⟩ := hne
          exact ⟨B, hB, by simp⟩
        | insert ha hs ih =>
          rename_i a s
          obtain ⟨B, hB, hBs⟩ := ih (fun x hx => hts (Set.mem_insert_of_mem _ hx))
          refine ⟨a ∩ B, hinter _ (hts (Set.mem_insert _ _)) _ hB, ?_⟩
          rw [Set.sInter_insert]
          exact Set.inter_subset_inter_right _ hBs
      obtain ⟨B, hB, hBs⟩ := key t hts htf
      exact ⟨B, hB, hBs.trans hsub⟩
    · rintro ⟨B, hB, hBU⟩
      exact ⟨{B}, Set.singleton_subset_iff.mpr hB, Set.finite_singleton _, by rwa [Set.sInter_singleton]⟩
  refine ⟨hgen, ?_⟩
  rw [Filter.neBot_iff]
  constructor
  · intro h hem
    apply h
    rw [← Filter.empty_mem_iff_bot, hgen]
    exact ⟨∅, hem, subset_rfl⟩
  · intro h hb
    rw [← Filter.empty_mem_iff_bot, hgen] at hb
    obtain ⟨B, hB, hBe⟩ := hb
    exact h (by rwa [Set.subset_empty_iff.mp hBe] at hB)
