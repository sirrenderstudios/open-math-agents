import OMAStatements.S_mo_466018
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_466018.main := by
  intro p _
  refine ⟨PadicInt.maximalIdeal_eq_span_p, ⟨?_⟩⟩
  exact (Ideal.quotEquivOfEq PadicInt.ker_toZMod.symm).trans
    (RingHom.quotientKerEquivOfSurjective (ZMod.ringHom_surjective PadicInt.toZMod))
