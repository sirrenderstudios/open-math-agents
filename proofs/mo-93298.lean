import OMAStatements.S_mo_93298
import Mathlib

open CategoryTheory Opposite TopCat

theorem OMA.solution : type_of% @OMA.S_mo_93298.main := by
  intro X F s t h
  exact TopCat.Presheaf.section_ext F ⊤ s t (fun x hx => congrFun h x)
