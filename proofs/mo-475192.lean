import OMAStatements.S_mo_475192
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_475192.main := by
  intro k A _ _ _ _
  haveI : IsArtinianRing A := IsArtinianRing.of_finite k A
  exact ⟨this, inferInstance, fun P hP => by haveI := hP; exact IsArtinianRing.isMaximal_of_isPrime P⟩
