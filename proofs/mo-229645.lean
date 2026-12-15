import OMAStatements.S_mo_229645
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_229645.main := by
  intro S _ _ B H E hHE hsym
  have hc : ∀ x, H (E x) = -(E (H x)) := fun x => by
    simpa using LinearMap.congr_fun hHE x
  have part1 : ∀ φ ψ, B (H (E φ)) ψ + B φ (H (E ψ)) = 0 := by
    intro φ ψ
    rcases hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2, hc ψ, map_neg]; ring
    · rw [h1, h2, hc ψ, map_neg]; ring
  refine ⟨part1, ?_⟩
  intro D Dbar d hD hd φ ψ
  rw [hd, hD, hD]
  simp only [map_sub, map_smulₛₗ, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    map_div₀, map_one, map_ofNat]
  linear_combination (-(1 / 2 : ℂ)) * part1 φ ψ
