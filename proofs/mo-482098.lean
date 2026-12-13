import OMAStatements.S_mo_482098
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_482098.main := by
  refine ⟨fun R S M _ _ _ _ _ _ _ => ⟨⟨KaehlerDifferential.linearMapEquivDerivation R S⟩,
    fun d => ⟨d.liftKaehlerDifferential, fun x => d.liftKaehlerDifferential_comp_D x,
      fun f hf => ?_⟩⟩, fun R S _ _ _ _ => inferInstance⟩
  apply Derivation.liftKaehlerDifferential_unique
  ext x
  show f (KaehlerDifferential.D R S x) = d.liftKaehlerDifferential (KaehlerDifferential.D R S x)
  rw [hf x, d.liftKaehlerDifferential_comp_D x]
