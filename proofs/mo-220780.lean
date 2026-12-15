import OMAStatements.S_mo_220780
import Mathlib

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_220780.main := by
  intro D _ hP hE
  exact has_limits_of_hasEqualizers_and_products
