import OMAStatements.S_mo_345326
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_345326.main := by
  intro k A _ _ _ ε I I2
  refine ⟨?_, ?_⟩
  · exact RingHom.ker_isMaximal_of_surjective ε.toRingHom
      (fun c => ⟨algebraMap k A c, by simp⟩)
  · obtain ⟨s, hs⟩ := (Submodule.mkQ I2).exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.2 (Submodule.mkQ_surjective I2))
    exact ⟨s, hs⟩
