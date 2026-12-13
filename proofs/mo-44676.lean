import OMAStatements.S_mo_44676
import Mathlib

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_44676.main := by
  constructor
  · intro C D _ _ L R adj hL X hX
    haveI := hL
    exact adj.map_injective X hX
  · intro C D _ _ L R adj hR X hX
    haveI := hR
    exact adj.map_projective X hX
