import OMAStatements.S_mo_316652
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_316652.main := by
  constructor
  · intro V _ _ D γ hDγ hγ μ v hv hDv
    constructor
    · intro h0
      have h1 := LinearMap.congr_fun hγ v
      simp only [LinearMap.comp_apply, LinearMap.id_apply] at h1
      rw [h0, map_zero] at h1
      exact hv h1.symm
    · have h1 := LinearMap.congr_fun hDγ v
      simp only [LinearMap.comp_apply, LinearMap.neg_apply] at h1
      rw [h1, hDv, map_smul, neg_smul]
  · intro A _ _ D γ hDγ hγ
    have gD : γ * D * γ = -D := by
      have h1 : γ * D = -(D * γ) := by rw [hDγ, neg_neg]
      rw [h1, neg_mul, mul_assoc, hγ, mul_one]
    have key : ∀ μ : ℂ, IsUnit (algebraMap ℂ A μ - D) → IsUnit (algebraMap ℂ A (-μ) - D) := by
      intro μ h
      have c : γ * algebraMap ℂ A μ = algebraMap ℂ A μ * γ := (Algebra.commutes μ γ).symm
      have e : algebraMap ℂ A (-μ) - D = -(γ * (algebraMap ℂ A μ - D) * γ) := by
        rw [mul_sub, sub_mul, c, mul_assoc, hγ, mul_one, gD, map_neg]
        abel
      have hγu : IsUnit γ := ⟨⟨γ, γ, hγ, hγ⟩, rfl⟩
      rw [e]
      exact ((hγu.mul h).mul hγu).neg
    intro μ
    rw [spectrum.mem_iff, spectrum.mem_iff, not_iff_not]
    constructor
    · exact key μ
    · intro h
      have := key (-μ) h
      rwa [neg_neg] at this
