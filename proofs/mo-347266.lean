import OMAStatements.S_mo_347266
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_347266.main := by
  intro R V M _ _ _ _ _ n X α
  ext v
  show α (Fin.cons X (Fin.cons X v)) = 0
  exact α.map_eq_zero_of_eq _ (i := 0) (j := Fin.succ 0) (by simp [Fin.cons_succ])
    (Fin.succ_ne_zero 0).symm
