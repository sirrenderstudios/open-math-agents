-- Upstream: statements/mo-506993.lean (declaration OMA.S_mo_506993.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_506993
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_506993.main := by
  refine ⟨?_, ?_⟩
  · intro H _ _ G L B C hC hG hL hsym hpos hle
    have hM1 : (1 : ℝ) ≤ max 1 C := le_max_left 1 C
    have hMC : C ≤ max 1 C := le_max_right 1 C
    have h1 : ∀ φ, B φ φ ≤ max 1 C * (G φ + L φ) := by
      intro φ
      nlinarith [hG φ, hL φ, hle φ]
    refine ⟨h1, fun φ ψ => ?_⟩
    have hq : ∀ x : ℝ, 0 ≤ B ψ ψ * (x * x) + 2 * B φ ψ * x + B φ φ := by
      intro x
      have := hpos (φ + x • ψ)
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at this
      rw [hsym ψ φ] at this
      nlinarith
    have hd := discrim_le_zero hq
    unfold discrim at hd
    have hM0 : (0 : ℝ) ≤ max 1 C := by linarith
    have ha : 0 ≤ G φ + L φ := add_nonneg (hG φ) (hL φ)
    have hb : 0 ≤ G ψ + L ψ := add_nonneg (hG ψ) (hL ψ)
    have hpp := hpos φ
    have hqq := hpos ψ
    have hprod : B φ φ * B ψ ψ ≤ (max 1 C * (G φ + L φ)) * (max 1 C * (G ψ + L ψ)) :=
      mul_le_mul (h1 φ) (h1 ψ) hqq (by positivity)
    have key : |B φ ψ| ≤ Real.sqrt ((max 1 C * (G φ + L φ)) * (max 1 C * (G ψ + L ψ))) :=
      Real.abs_le_sqrt (by nlinarith)
    rw [show (max 1 C * (G φ + L φ)) * (max 1 C * (G ψ + L ψ)) =
        max 1 C ^ 2 * ((G φ + L φ) * (G ψ + L ψ)) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hM0, Real.sqrt_mul ha] at key
    linarith [key, mul_assoc (max 1 C) (Real.sqrt (G φ + L φ)) (Real.sqrt (G ψ + L ψ))]
  · intro U W Z _ _ _ _ _ _ A B T P ν u w hT hAu hinj hBw hw
    refine ⟨fun k => ?_, hw.map' _ (LinearMap.ker_eq_bot'.2 hinj)⟩
    rw [hT, hAu, hBw, map_smul, LinearMap.smul_apply, map_smul, neg_smul, neg_add_cancel]
