-- Upstream: statements/mo-466157.lean (declaration OMA.S_mo_466157.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_466157
import Mathlib

open OMA.S_mo_466157

theorem OMA.solution : type_of% @OMA.S_mo_466157.main := by
  constructor
  · intro R _ n A
    exact Matrix.isUnit_iff_isUnit_det A
  · intro R _ I n
    refine ⟨(Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk I)).ker, inferInstance, fun X => ?_⟩
    rw [MonoidHom.mem_ker, Units.ext_iff, ← Matrix.ext_iff]
    refine forall_congr' fun i => forall_congr' fun j => ?_
    have e1 : ((1 : Matrix.GeneralLinearGroup (Fin n) (R ⧸ I)) : Matrix (Fin n) (Fin n) (R ⧸ I)) i j =
        Ideal.Quotient.mk I ((1 : Matrix (Fin n) (Fin n) R) i j) := by
      by_cases h : i = j <;> simp [h, Matrix.one_apply]
    rw [e1, ← Ideal.Quotient.eq]
    rfl
