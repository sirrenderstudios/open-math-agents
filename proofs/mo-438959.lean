-- Upstream: statements/mo-438959.lean (declaration OMA.S_mo_438959.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_438959
import Mathlib

open OMA.S_mo_438959

theorem OMA.solution : type_of% @OMA.S_mo_438959.main := by
  intro n i j
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · subst h
    rw [Finset.card_eq_one]
    refine ⟨{i}, ?_⟩
    ext S
    simp only [mappingSet, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
      Finset.mem_singleton]
    constructor
    · rintro ⟨hi, -, h⟩
      ext x
      simp only [Finset.mem_singleton]
      exact ⟨fun hx => le_antisymm (h x hx).2 (h x hx).1, fun hx => hx ▸ hi⟩
    · rintro rfl
      simp
  · rw [← Fin.card_Ioo, ← Finset.card_powerset]
    symm
    apply Finset.card_nbij' (fun T => insert i (insert j T)) (fun S => (S.erase i).erase j)
    · intro T hT
      rw [Finset.mem_coe, Finset.mem_powerset] at hT
      simp only [Finset.mem_coe, mappingSet, Finset.mem_filter, Finset.mem_powerset,
        Finset.subset_univ, true_and, Finset.mem_insert, true_or, or_true]
      rintro x (rfl | rfl | hx)
      · exact ⟨le_rfl, h.le⟩
      · exact ⟨h.le, le_rfl⟩
      · have := Finset.mem_Ioo.1 (hT hx)
        exact ⟨this.1.le, this.2.le⟩
    · intro S hS
      simp only [Finset.mem_coe, mappingSet, Finset.mem_filter, Finset.mem_powerset,
        Finset.subset_univ, true_and] at hS ⊢
      intro x hx
      simp only [Finset.mem_erase] at hx
      have := hS.2.2 x hx.2.2
      exact Finset.mem_Ioo.2 ⟨lt_of_le_of_ne this.1 (Ne.symm hx.2.1), lt_of_le_of_ne this.2 hx.1⟩
    · intro T hT
      rw [Finset.mem_coe, Finset.mem_powerset] at hT
      ext x
      simp only [Finset.mem_erase, Finset.mem_insert]
      constructor
      · rintro ⟨hxj, hxi, rfl | rfl | hx⟩
        · exact absurd rfl hxi
        · exact absurd rfl hxj
        · exact hx
      · intro hx
        have := Finset.mem_Ioo.1 (hT hx)
        exact ⟨ne_of_lt this.2, ne_of_gt this.1, Or.inr (Or.inr hx)⟩
    · intro S hS
      simp only [Finset.mem_coe, mappingSet, Finset.mem_filter, Finset.mem_powerset,
        Finset.subset_univ, true_and] at hS
      ext x
      simp only [Finset.mem_erase, Finset.mem_insert]
      constructor
      · rintro (rfl | rfl | ⟨-, -, hx⟩)
        · exact hS.1
        · exact hS.2.1
        · exact hx
      · intro hx
        by_cases hxi : x = i
        · exact Or.inl hxi
        · by_cases hxj : x = j
          · exact Or.inr (Or.inl hxj)
          · exact Or.inr (Or.inr ⟨hxj, hxi, hx⟩)
  · rw [Finset.card_eq_zero, mappingSet, Finset.filter_eq_empty_iff]
    rintro S - ⟨-, hj, hS⟩
    exact absurd (hS j hj).1 (not_le.2 h)
