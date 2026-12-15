import OMAStatements.S_mo_194087
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_194087.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro δ κ κ' hk h I F hF hc
    exact h I F hF (fun J hJ S hS => hc J (hJ.trans_le hk) S hS)
  · intro δ' δ κ hd h I F hF hc
    obtain ⟨U, hU, hUc⟩ := h I F hF hc
    exact ⟨U, hU, fun J hJ S hS => hUc J (hJ.trans_le hd) S hS⟩
  · intro κ I F hF _
    obtain ⟨U, hU⟩ := @Ultrafilter.exists_le _ F hF
    refine ⟨U, hU, fun J hJ S hS => ?_⟩
    have : Finite J := Cardinal.lt_aleph0_iff_finite.1 hJ
    exact Filter.iInter_mem.2 hS
