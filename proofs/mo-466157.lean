-- Upstream: statements/mo-466157.lean (declaration OMA.S_mo_466157.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_466157
import Mathlib

open OMA.S_mo_466157

theorem OMA.solution : type_of% @OMA.S_mo_466157.main := by
  refine ⟨fun R _ n A => Matrix.isUnit_iff_isUnit_det A, fun R _ I n => ?_⟩
  let f : Matrix.GeneralLinearGroup (Fin n) R →* Matrix.GeneralLinearGroup (Fin n) (R ⧸ I) :=
    Units.map (Ideal.Quotient.mk I).mapMatrix.toMonoidHom
  refine ⟨f.ker, inferInstance, fun X => ?_⟩
  rw [MonoidHom.mem_ker, Units.ext_iff, ← Matrix.ext_iff]
  refine forall_congr' fun i => forall_congr' fun j => ?_
  rw [← Ideal.Quotient.eq]
  simp only [f, Units.coe_map, Units.val_one, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe,
    RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.one_apply]
  split_ifs <;> simp
