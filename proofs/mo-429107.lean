import OMAStatements.S_mo_429107
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_429107.main := by
  intro G B _ _ _ n
  let D : Subgroup G := { carrier := {σ : G | ∀ b : B, σ • b ∈ n ↔ b ∈ n}, mul_mem' := fun {σ τ} hσ hτ b => by rw [mul_smul]; exact (hσ (τ • b)).trans (hτ b), one_mem' := fun b => by rw [one_smul], inv_mem' := fun {σ} hσ b => by have h := hσ (σ⁻¹ • b); rw [smul_inv_smul] at h; exact h.symm }
  have hD : ∀ σ : G, σ ∈ D ↔ ∀ b : B, σ • b ∈ n ↔ b ∈ n := fun σ => Iff.rfl
  let S : Subring B := { carrier := {b : B | ∀ σ ∈ D, σ • b = b}, mul_mem' := fun {a b} ha hb σ hσ => by rw [smul_mul', ha σ hσ, hb σ hσ], one_mem' := fun σ _ => smul_one σ, add_mem' := fun {a b} ha hb σ hσ => by rw [smul_add, ha σ hσ, hb σ hσ], zero_mem' := fun σ _ => smul_zero σ, neg_mem' := fun {a} ha σ hσ => by rw [smul_neg, ha σ hσ] }
  exact ⟨D, S, hD, fun b => Iff.rfl⟩
