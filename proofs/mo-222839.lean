import OMAStatements.S_mo_222839
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_222839.main := by
  intro R M _ _ _ _ _ x h
  rw [eq_top_iff]
  refine Submodule.le_of_le_smul_of_le_jacobson_bot (I := IsLocalRing.maximalIdeal R)
    Module.Finite.fg_top (IsLocalRing.maximalIdeal_le_jacobson ⊥) ?_
  rw [h]
