import OMAStatements.S_mo_119098
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_119098.main := by
  have key : ∀ {R S : Type} [CommRing R] [CommRing S] (f : R →+* S),
      (∀ x ∈ nonZeroDivisors R, IsUnit (f x)) →
      ∃! g : Localization (nonZeroDivisors R) →+* S,
        g.comp (algebraMap R (Localization (nonZeroDivisors R))) = f := by
    intro R S _ _ f hf
    refine ⟨IsLocalization.lift (M := nonZeroDivisors R) (fun y => hf y.1 y.2),
      IsLocalization.lift_comp _, fun g hg => ?_⟩
    apply IsLocalization.ringHom_ext (nonZeroDivisors R)
    rw [hg, IsLocalization.lift_comp]
  refine ⟨key, ?_⟩
  intro R S _ _ f hf
  refine key _ (fun x hx => ?_)
  exact IsLocalization.map_units _ (⟨f x, hf x hx⟩ : nonZeroDivisors S)
