-- Upstream: statements/mo-324934.lean (declaration OMA.S_mo_324934.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_324934
import Mathlib

open OMA.S_mo_324934

theorem OMA.solution : type_of% @OMA.S_mo_324934.main := by
  intro X
  refine ⟨?_, ?_, ?_⟩
  · intro hX P _ _ f _ hinj A hA
    have hc : Set.Countable A := (Set.Countable.preimage hX hinj).mono hA
    refine ⟨A, ?_, Set.inter_eq_left.mpr hA⟩
    unfold OMA.S_mo_324934.IsSigmaCompact
    rcases A.eq_empty_or_nonempty with rfl | hne
    · exact ⟨fun _ => ∅, fun _ => isCompact_empty, by simp⟩
    · obtain ⟨g, hg⟩ := hc.exists_eq_range hne
      exact ⟨fun n => {g n}, fun n => isCompact_singleton, by rw [hg, Set.range_eq_iUnion]⟩
  · intro hU P hP A hA
    exact hU P Subtype.val continuous_subtype_val Subtype.val_injective A hA
  · intro hS A hA
    have hP : PolishSpace (Set.univ : Set ℝ) := isClosed_univ.polishSpace
    obtain ⟨C, hC, hCA⟩ := hS Set.univ hP (Subtype.val ⁻¹' A) (fun x hx => hA hx)
    refine ⟨Subtype.val '' C, ?_, ?_⟩
    · unfold OMA.S_mo_324934.IsSigmaCompact at hC ⊢
      obtain ⟨K, hK, rfl⟩ := hC
      exact ⟨fun n => Subtype.val '' K n, fun n => (hK n).image continuous_subtype_val, by rw [Set.image_iUnion]⟩
    · ext x
      constructor
      · rintro ⟨⟨y, hy, rfl⟩, hx⟩
        have h : y ∈ C ∩ Subtype.val ⁻¹' X := ⟨hy, hx⟩
        rw [hCA] at h
        exact h
      · intro hx
        have h : (⟨x, trivial⟩ : (Set.univ : Set ℝ)) ∈ C ∩ Subtype.val ⁻¹' X := by rw [hCA]; exact hx
        exact ⟨⟨_, h.1, rfl⟩, hA hx⟩
