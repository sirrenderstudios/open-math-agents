import OMAStatements.S_mo_464650
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_464650.main := by
  intro A _ a
  rw [AddMonoidHom.mem_ker]
  constructor
  · intro h n
    have h1 : (QuotientAddGroup.mk a : A ⧸ OMA.S_mo_464650.nMulSubgroup A n) = 0 := congrFun h n
    exact (QuotientAddGroup.eq_zero_iff a).1 h1
  · intro h
    funext n
    exact (QuotientAddGroup.eq_zero_iff a).2 (h n)
