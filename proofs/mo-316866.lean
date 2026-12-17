-- Upstream: statements/mo-316866.lean (declaration OMA.S_mo_316866.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_316866
import Mathlib

open OMA.S_mo_316866

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_316866.main) := by
  intro h
  let x : Word 1 1 := ⟨![((0 : Fin 2), false), ((1 : Fin 2), true)], by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all⟩
  let y : Word 1 2 := ⟨![((0 : Fin 2), false), ((1 : Fin 2), true), ((1 : Fin 2), false)], by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all⟩
  have hS1 : InStage ((1 : Fin 2).val + 1) x := by
    right
    intro i hi
    fin_cases i <;> simp_all [x]
  have hS2 : ¬ InStage (1 : Fin 2).val x := by
    rintro (⟨g, hg⟩ | hb)
    · fin_cases g
      · exact hg 0 rfl
      · exact hg 1 rfl
    · have := hb 1 (by simp [x])
      simp [x] at this
  have hx : Nondegenerate x := by
    intro i
    fin_cases i
    simp [x]
  have hy : Nondegenerate y := by
    intro i
    fin_cases i <;> simp [y]
  have hA : AppendedAt (1 : Fin 2) x y 2 := by
    refine ⟨rfl, ?_, ?_⟩
    · intro k _
      fin_cases k <;> decide
    · intro k
      fin_cases k <;> rfl
  have := (h 1 one_pos 1 1 x y 2 hS1 hS2 hx hy hA).2
  exact absurd this (by decide)
