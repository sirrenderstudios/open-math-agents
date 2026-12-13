import OMAStatements.S_mo_439591
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_439591.main := by
  intro n p₀ p₁ p θ h0 h1 hp hθ0 hθ1 h f
  have hθ' : 0 < 1 - θ := by linarith
  have hne : 1 - θ ≠ 0 := hθ'.ne'
  obtain ⟨u, hu_def⟩ : ∃ u : ℝ, u = p * (1 - θ) / p₀ := ⟨_, rfl⟩
  obtain ⟨w, hw_def⟩ : ∃ w : ℝ, w = p * θ / p₁ := ⟨_, rfl⟩
  have hu : 0 < u := by rw [hu_def]; exact div_pos (mul_pos hp hθ') h0
  have hw : 0 < w := by rw [hw_def]; exact div_pos (mul_pos hp hθ0) h1
  have huw : u + w = 1 := by
    have e : u + w = p * ((1 - θ) / p₀ + θ / p₁) := by rw [hu_def, hw_def]; ring
    rw [e, ← h]
    field_simp
  have hconj : (u⁻¹).HolderConjugate (w⁻¹) :=
    Real.holderConjugate_iff.2 ⟨(one_lt_inv₀ hu).2 (by linarith), by rw [inv_inv, inv_inv]; exact huw⟩
  have H := Real.inner_le_Lp_mul_Lq Finset.univ (fun i => |f i| ^ (p * (1 - θ)))
    (fun i => |f i| ^ (p * θ)) hconj
  have e1 : ∀ i, |f i| ^ (p * (1 - θ)) * |f i| ^ (p * θ) = |f i| ^ p := fun i => by
    rw [← Real.rpow_add' (abs_nonneg _) (by rw [show p * (1 - θ) + p * θ = p by ring]; exact hp.ne')]
    congr 1
    ring
  have e2 : ∀ i, |(|f i| ^ (p * (1 - θ)))| ^ (u⁻¹) = |f i| ^ p₀ := fun i => by
    rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), ← Real.rpow_mul (abs_nonneg _)]
    congr 1
    rw [hu_def]
    field_simp
  have e3 : ∀ i, |(|f i| ^ (p * θ))| ^ (w⁻¹) = |f i| ^ p₁ := fun i => by
    rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), ← Real.rpow_mul (abs_nonneg _)]
    congr 1
    rw [hw_def]
    field_simp
  simp only [e1, e2, e3, one_div, inv_inv] at H
  have hA : 0 ≤ ∑ i : Fin n, |f i| ^ p₀ :=
    Finset.sum_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg _) _
  have hB : 0 ≤ ∑ i : Fin n, |f i| ^ p₁ :=
    Finset.sum_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg _) _
  have hC : 0 ≤ ∑ i : Fin n, |f i| ^ p :=
    Finset.sum_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg _) _
  have hfin : ((∑ i : Fin n, |f i| ^ p₀) ^ u * (∑ i : Fin n, |f i| ^ p₁) ^ w) ^ (1 / p) =
      ((∑ i : Fin n, |f i| ^ p₀) ^ (1 / p₀)) ^ (1 - θ) *
        ((∑ i : Fin n, |f i| ^ p₁) ^ (1 / p₁)) ^ θ := by
    rw [Real.mul_rpow (Real.rpow_nonneg hA _) (Real.rpow_nonneg hB _)]
    simp only [← Real.rpow_mul hA, ← Real.rpow_mul hB]
    have ea : u * (1 / p) = 1 / p₀ * (1 - θ) := by rw [hu_def]; field_simp
    have eb : w * (1 / p) = 1 / p₁ * θ := by rw [hw_def]; field_simp
    rw [ea, eb]
  rw [← hfin]
  exact Real.rpow_le_rpow hC H (by positivity)
