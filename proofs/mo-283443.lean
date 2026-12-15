import OMAStatements.S_mo_283443
import Mathlib

open Cardinal Ordinal Order

theorem OMA.solution : type_of% @OMA.S_mo_283443.main := by
  refine ⟨fun κ hκ => lt_cof_ord_power hκ one_lt_two, ⟨?_, ?_⟩, ?_⟩
  · rw [ord_aleph, cof_omega isSuccLimit_omega0, cof_omega0]
  · intro h
    have := lt_cof_ord_power (le_refl ℵ₀) (one_lt_two : (1 : Cardinal) < 2)
    rw [h, ord_aleph, cof_omega isSuccLimit_omega0, cof_omega0] at this
    exact lt_irrefl _ this
  · intro κ hκ
    have e : (ℵ_ (succ κ).ord).ord.cof = succ κ := by
      rw [ord_aleph, cof_omega (isSuccLimit_ord (hκ.trans (le_succ κ)))]
      exact (isRegular_succ hκ).cof_ord
    exact ⟨e, by rw [e]; exact lt_succ κ⟩
