import OMAStatements.S_mo_83403
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_83403.main := by
  refine ⟨fun R M _ _ _ _ _ => ⟨fun _ => inferInstance, fun _ => inferInstance⟩,
    fun R S _ _ _ _ _ _ hinj => ?_⟩
  haveI : Module.IsTorsionFree R S := Module.isTorsionFree_iff_smul_eq_zero.2 (fun r s h => by
    rw [Algebra.smul_def, mul_eq_zero] at h
    exact h.imp (fun h0 => hinj (by rw [h0, map_zero])) id)
  infer_instance
