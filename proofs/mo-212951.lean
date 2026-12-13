import OMAStatements.S_mo_212951
import Mathlib

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_212951.main := by
  refine ⟨fun P => ?_⟩
  letI := P
  have z : ((1 : Fin 2) ⟶ 0) := 0
  exact absurd (leOfHom z) (by decide)
