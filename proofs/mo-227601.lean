import OMAStatements.S_mo_227601
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_227601.main := by
  refine ⟨fun κ => Cardinal.cantor κ, fun κ μ h => Cardinal.power_le_power_left two_ne_zero h,
    fun κ h => ⟨Cardinal.lt_power_cof_ord h, Cardinal.lt_cof_ord_power h (by norm_num)⟩⟩
