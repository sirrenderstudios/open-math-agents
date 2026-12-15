import OMAStatements.S_mo_231781
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_231781.main := by
  refine ⟨?_, ?_⟩
  · intro T U V shT shU tensor h s hs ⟨t, ht⟩ hinj
    apply ht
    apply hinj
    show tensor (shT t) s = tensor t s
    rw [h, hs]
  · intro T _ sh t ht
    apply strictMono_int_of_lt_succ
    intro n
    have e : (sh ^ (n + 1)) t = (sh ^ n) (sh t) := by rw [zpow_add_one]; rfl
    rw [e]
    exact (sh ^ n).strictMono ht
