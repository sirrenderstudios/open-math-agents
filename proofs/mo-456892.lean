-- Upstream: statements/mo-456892.lean (declaration OMA.S_mo_456892.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_456892
import Mathlib

open OMA.S_mo_456892

theorem OMA.solution : type_of% @OMA.S_mo_456892.main := by
  intro S ℬ hne hcl
  have key : ∀ U : Set S, U ∈ Filter.generate ℬ ↔ ∃ B ∈ ℬ, B ⊆ U := by
    intro U
    constructor
    · intro h
      have h' : Filter.GenerateSets ℬ U := h
      clear h
      induction h' with
      | basic hs => exact ⟨_, hs, subset_rfl⟩
      | univ =>
        obtain ⟨B, hB⟩ := hne
        exact ⟨B, hB, Set.subset_univ _⟩
      | superset _ hst ih =>
        obtain ⟨B, hB, hBs⟩ := ih
        exact ⟨B, hB, hBs.trans hst⟩
      | inter _ _ ih1 ih2 =>
        obtain ⟨B1, h1, s1⟩ := ih1
        obtain ⟨B2, h2, s2⟩ := ih2
        exact ⟨B1 ∩ B2, hcl _ h1 _ h2, Set.inter_subset_inter s1 s2⟩
    · rintro ⟨B, hB, hBU⟩
      exact Filter.mem_of_superset (Filter.GenerateSets.basic hB) hBU
  refine ⟨key, ?_⟩
  rw [Filter.neBot_iff, Ne, ← Filter.empty_mem_iff_bot, key]
  constructor
  · intro h hE
    exact h ⟨∅, hE, subset_rfl⟩
  · rintro h ⟨B, hB, hBe⟩
    rw [Set.subset_empty_iff.mp hBe] at hB
    exact h hB
