import OMAStatements.S_mo_487375
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_487375.main := by
  intro K V _ _ _ r g σ x
  induction x using PiTensorProduct.induction_on with
  | smul_tprod c f => simp [PiTensorProduct.map_tprod, PiTensorProduct.reindex_tprod]
  | add a b ha hb => simp only [map_add, ha, hb]
