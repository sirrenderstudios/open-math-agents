import OMAStatements.S_mo_339573
import Mathlib

open scoped ComplexOrder

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_339573.main) := by
  intro h
  have key := h 1 le_rfl (-1) 1 (Matrix.isHermitian_one.neg) Matrix.PosDef.one (by simp)
  have dA : IsUnit ((1 : Matrix (Fin 1) (Fin 1) ℂ) + Complex.I • (1 : Matrix (Fin 1) (Fin 1) ℂ)).det := by
    rw [isUnit_iff_ne_zero, Matrix.det_unique]
    intro e
    have := congrArg Complex.re e
    simp at this
  have dB : IsUnit ((-1 : Matrix (Fin 1) (Fin 1) ℂ) + Complex.I • (1 : Matrix (Fin 1) (Fin 1) ℂ)).det := by
    rw [isUnit_iff_ne_zero, Matrix.det_unique]
    intro e
    have := congrArg Complex.re e
    simp at this
  have e : (1 : Matrix (Fin 1) (Fin 1) ℂ) + Complex.I • (1 : Matrix (Fin 1) (Fin 1) ℂ)
      = (-1 : Matrix (Fin 1) (Fin 1) ℂ) + Complex.I • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    rw [← Matrix.nonsing_inv_nonsing_inv _ dA, key, Matrix.nonsing_inv_nonsing_inv _ dB]
  have e2 := congrArg Complex.re (congrFun (congrFun e 0) 0)
  simp at e2
  norm_num at e2
