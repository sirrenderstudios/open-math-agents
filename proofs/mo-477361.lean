-- Upstream: statements/mo-477361.lean (declaration OMA.S_mo_477361.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_477361
import Mathlib

open OMA.S_mo_477361

theorem OMA.solution : type_of% @OMA.S_mo_477361.main := by
  intro C _ F a X β hβ
  refine ⟨fun y => β a (CategoryTheory.CategoryStruct.id a, y), ?_, ?_⟩
  · intro h v x
    show β a (CategoryTheory.CategoryStruct.id a, F.map v x) = β h (v, x)
    rw [hβ h a v (CategoryTheory.CategoryStruct.id a) x, CategoryTheory.Category.comp_id]
  · intro u hu
    funext y
    have h := hu a (CategoryTheory.CategoryStruct.id a) y
    simpa using h
