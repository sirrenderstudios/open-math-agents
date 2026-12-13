import OMAStatements.S_mo_432542
import Mathlib

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_432542.main := by
  rintro C _ I ⟨hI⟩
  refine ⟨Limits.IsInitial.ofUniqueHom (fun P => ⟨hI.to P.X, hI.hom_ext _ _⟩) (fun P m => ?_)⟩
  apply Idempotents.Karoubi.hom_ext
  exact hI.hom_ext _ _
