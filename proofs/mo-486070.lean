import OMAStatements.S_mo_486070
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_486070.main := by
  intro H hH
  rw [eq_top_iff]
  intro q _
  have h := H.nsmul_index_mem (q / H.index)
  rwa [nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hH)] at h
