-- Upstream: statements/mo-477681.lean (declaration OMA.S_mo_477681.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_477681
import Mathlib

open OMA.S_mo_477681

theorem OMA.solution : type_of% @OMA.S_mo_477681.main := by
  intro F _ n
  have hinv : ∀ g : Matrix.GeneralLinearGroup (Fin n) F, (g⁻¹).val.det * g.val.det = 1 := by
    intro g
    rw [← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.det_one]
  refine ⟨{ carrier := {g | ‖g.val.det‖ = 1}, mul_mem' := ?_, one_mem' := ?_, inv_mem' := ?_ }, ⟨?_⟩, fun g => Iff.rfl⟩
  · intro a b ha hb
    have ha' : ‖a.val.det‖ = 1 := ha
    have hb' : ‖b.val.det‖ = 1 := hb
    show ‖(a * b).val.det‖ = 1
    rw [Units.val_mul, Matrix.det_mul, norm_mul, ha', hb', mul_one]
  · show ‖(1 : Matrix.GeneralLinearGroup (Fin n) F).val.det‖ = 1
    simp
  · intro a ha
    have ha' : ‖a.val.det‖ = 1 := ha
    show ‖(a⁻¹).val.det‖ = 1
    have h := congrArg norm (hinv a)
    rw [norm_mul, ha', mul_one, norm_one] at h
    exact h
  · intro a ha g
    have ha' : ‖a.val.det‖ = 1 := ha
    show ‖(g * a * g⁻¹).val.det‖ = 1
    rw [Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, norm_mul, norm_mul, ha', mul_one, ← norm_mul, mul_comm, hinv g, norm_one]
