-- Upstream: statements/mo-154138.lean (declaration OMA.S_mo_154138.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_154138
import Mathlib

open OMA.S_mo_154138

namespace OMA.H_mo_154138

theorem jac : IsJacobsonRing ℤ := by
  rw [isJacobsonRing_iff_prime_eq]
  intro P hP
  by_cases h : P = ⊥
  · subst h
    refine le_antisymm (fun x hx => ?_) Ideal.le_jacobson
    rw [Ideal.mem_jacobson_bot] at hx
    rcases Int.isUnit_iff.mp (hx x) with h1 | h1
    · have : x * x = 0 := by linarith
      simp [mul_self_eq_zero.mp this]
    · nlinarith [mul_self_nonneg x]
  · have : P.IsMaximal := IsPrime.to_maximal_ideal (hpi := hP) h
    exact Ideal.jacobson_eq_self_of_isMaximal

theorem finite_of_field (K : Type) [Field K] [Algebra.FiniteType ℤ K] : Finite K := by
  have := jac
  have hfin : Module.Finite ℤ K := finite_of_finite_type_of_isJacobsonRing ℤ K
  have hint : Algebra.IsIntegral ℤ K := Algebra.IsIntegral.of_finite ℤ K
  have hmax : (Ideal.comap (algebraMap ℤ K) (⊥ : Ideal K)).IsMaximal :=
    Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (⊥ : Ideal K)
  obtain ⟨p, hp⟩ := CharP.exists K
  rcases CharP.char_is_prime_or_zero K p with hpp | hp0
  · have : Fact p.Prime := ⟨hpp⟩
    let _ : Algebra (ZMod p) K := ZMod.algebra K p
    have : Module.Finite (ZMod p) K := Module.Finite.of_restrictScalars_finite ℤ (ZMod p) K
    exact Module.finite_of_finite (ZMod p)
  · exfalso
    subst hp0
    have : CharZero K := CharP.charP_to_charZero K
    have hbot : Ideal.comap (algebraMap ℤ K) (⊥ : Ideal K) = ⊥ := by
      rw [← RingHom.ker_eq_comap_bot]
      exact (RingHom.injective_iff_ker_eq_bot _).mp (algebraMap ℤ K).injective_int
    rw [hbot] at hmax
    exact Int.not_isField (Ring.isField_iff_maximal_bot.mpr hmax)

end OMA.H_mo_154138

theorem OMA.solution : type_of% @OMA.S_mo_154138.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R K _ _ _ _ _ _
    constructor
    · intro h
      have hle : ringKrullDim R ≤ (0 : ℕ) := by rw [h]; rfl
      have : Ring.KrullDimLE 0 R := Ring.krullDimLE_iff.mpr hle
      have hF : IsField R := Ring.KrullDimLE.isField_of_isDomain
      have hs : Function.Surjective (algebraMap R K) :=
        (IsFractionRing.surjective_iff_isField (R := R) (K := K)).mpr hF
      have : Algebra.FiniteType ℤ K :=
        Algebra.FiniteType.of_surjective (algebraMap R K).toIntAlgHom hs
      exact OMA.H_mo_154138.finite_of_field K
    · intro h
      have : Finite R := Finite.of_injective _ (IsFractionRing.injective R K)
      exact ringKrullDim_eq_zero_of_isField (Finite.isDomain_to_isField R)
  · intro K _ _
    refine ⟨inferInstance, inferInstance, ringKrullDim_eq_zero_of_field K⟩
  · refine ⟨inferInstance, inferInstance, ?_⟩
    exact IsPrincipalIdealRing.ringKrullDim_eq_one ℤ Int.not_isField
