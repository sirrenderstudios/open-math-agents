import OMAStatements.S_mo_475232
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_475232.main := by
  intro N _
  refine ⟨fun A _ χ => Abelianization.commutator_subset_ker χ,
    fun x => ⟨fun hx A _ χ => ?_, fun h => ?_⟩⟩
  · exact MonoidHom.mem_ker.1 (Abelianization.commutator_subset_ker χ hx)
  · have := h (Abelianization N) Abelianization.of
    exact (QuotientGroup.eq_one_iff x).1 this
