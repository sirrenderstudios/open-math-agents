import OMAStatements.S_mo_380999
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_380999.main := by
  intro X _ _ _ A h
  have hA : ∀ q : ℚ, IsGδ (A q) := fun q => by simpa using h {q} isCompact_singleton
  obtain ⟨e, he⟩ := exists_surjective_nat ℚ
  have hU : (⋃ q : ℚ, A q) = ⋃ n : ℕ, A (e n) := (he.iUnion_comp A).symm
  refine ⟨⟨fun n => A (e n), fun n => hA (e n), hU⟩, ?_⟩
  rw [hU]
  exact MeasurableSet.iUnion fun n => (hA (e n)).measurableSet
