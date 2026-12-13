import OMAStatements.S_mo_437517
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_437517.main := by
  intro K L A _ _ _ _ _ f hf
  letI : LieRing A := LieRing.ofAssociativeRing
  have hlie : ∀ x y : L, f ⁅x, y⁆ = ⁅f x, f y⁆ := fun x y => by rw [hf]; rfl
  let g : L →ₗ⁅K⁆ A := { toLinearMap := f, map_lie' := by intro x y; exact hlie x y }
  refine ⟨UniversalEnvelopingAlgebra.lift K g, fun x => ?_, fun F hF => ?_⟩
  · exact UniversalEnvelopingAlgebra.lift_ι_apply K g x
  · apply UniversalEnvelopingAlgebra.hom_ext
    ext x
    have e : (UniversalEnvelopingAlgebra.lift K g) (UniversalEnvelopingAlgebra.ι K x) = f x :=
      UniversalEnvelopingAlgebra.lift_ι_apply K g x
    exact (hF x).trans e.symm
