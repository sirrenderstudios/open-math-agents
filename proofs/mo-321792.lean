import OMAStatements.S_mo_321792
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_321792.main := by
  intro R _ _
  have he : ∀ (σ : R ≃+* R) (r : R),
      (IsFractionRing.ringEquivOfRingEquiv σ : FractionRing R ≃+* FractionRing R)
        (algebraMap R (FractionRing R) r) = algebraMap R (FractionRing R) (σ r) :=
    fun σ r => IsFractionRing.ringEquivOfRingEquiv_algebraMap σ r
  have huniq : ∀ (σ : R ≃+* R) (τ : FractionRing R ≃+* FractionRing R),
      (∀ r : R, τ (algebraMap R (FractionRing R) r) = algebraMap R (FractionRing R) (σ r)) →
      τ = IsFractionRing.ringEquivOfRingEquiv σ := by
    intro σ τ h
    have h1 : (τ : FractionRing R →+* FractionRing R) =
        ((IsFractionRing.ringEquivOfRingEquiv σ : FractionRing R ≃+* FractionRing R) :
          FractionRing R →+* FractionRing R) := by
      apply IsLocalization.ringHom_ext (nonZeroDivisors R)
      ext r
      simp only [RingHom.comp_apply, RingEquiv.coe_toRingHom]
      rw [h r, he σ r]
    exact RingEquiv.ext fun x => RingHom.congr_fun h1 x
  let Φ : (R ≃+* R) →* (FractionRing R ≃+* FractionRing R) := { toFun := fun σ => IsFractionRing.ringEquivOfRingEquiv σ, map_one' := (huniq 1 1 (fun r => rfl)).symm, map_mul' := fun σ τ => (huniq (σ * τ) _ (fun r => (congrArg _ (he τ r)).trans (he σ (τ r)))).symm }
  refine ⟨Φ, ?_, fun σ => ⟨fun r => he σ r, fun τ h => huniq σ τ h⟩⟩
  intro σ τ hστ
  refine RingEquiv.ext fun r => ?_
  have h1 := he σ r
  have h2 : (IsFractionRing.ringEquivOfRingEquiv σ : FractionRing R ≃+* FractionRing R) =
      IsFractionRing.ringEquivOfRingEquiv τ := hστ
  rw [h2, he τ r] at h1
  exact (IsFractionRing.injective R (FractionRing R) h1).symm
