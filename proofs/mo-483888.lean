import OMAStatements.S_mo_483888
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_483888.main := by
  intro G _ _ g hg
  rcases eq_top_or_exists_le_coatom (Subgroup.centralizer ({g} : Set G)) with h | ⟨M, hM, hle⟩
  · exact absurd (Set.singleton_subset_iff.1 (Subgroup.centralizer_eq_top_iff_subset.1 h)) hg
  · exact ⟨M, hM, hle⟩
