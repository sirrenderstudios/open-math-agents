import OMAStatements.S_mo_142591
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_142591.main := by
  intro k B G _ _ _ _ _ _ _ hcard
  let R : B →ₗ[k] B := (Fintype.card G : k)⁻¹ • ∑ g : G, DistribMulAction.toLinearMap k B g
  have hR : ∀ b : B, R b = (Fintype.card G : k)⁻¹ • ∑ g : G, g • b := fun b => by
    show ((Fintype.card G : k)⁻¹ • ∑ g : G, DistribMulAction.toLinearMap k B g) b = _
    rw [LinearMap.smul_apply, LinearMap.sum_apply]
    rfl
  have hinv : ∀ b : B, ∀ g : G, g • R b = R b := by
    intro b g
    rw [hR, smul_comm]
    congr 1
    rw [Finset.smul_sum]
    simp_rw [smul_smul]
    exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun h => rfl)
  have hfix : ∀ a : B, (∀ g : G, g • a = a) → R a = a := by
    intro a ha
    rw [hR]
    simp only [ha, Finset.sum_const, Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul k, smul_smul, inv_mul_cancel₀ hcard, one_smul]
  refine ⟨R, hR, hinv, hfix, fun b => hfix _ (hinv b), fun a b ha => ?_⟩
  rw [hR, hR, mul_smul_comm, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun g _ => by rw [smul_mul', ha g]
