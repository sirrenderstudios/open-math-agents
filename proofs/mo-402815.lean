import OMAStatements.S_mo_402815
import Mathlib

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_402815.main :=
  ⟨⟨monTypeEquivalenceMon⟩, fun R _ => ⟨ModuleCat.monModuleEquivalenceAlgebra⟩⟩
