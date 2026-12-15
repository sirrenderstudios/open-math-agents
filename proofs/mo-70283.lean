import OMAStatements.S_mo_70283
import Mathlib

open OMA.S_mo_70283

theorem OMA.solution : type_of% @OMA.S_mo_70283.main := by
  intro K _ D t f ht hf hDt
  simp only [Dt, p1, p2, G1, G2, Derivation.leibniz_div, smul_eq_mul]
  field_simp
  ring
