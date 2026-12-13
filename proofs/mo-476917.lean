-- Upstream: statements/mo-476917.lean (declaration OMA.S_mo_476917.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_476917
import Mathlib

open OMA.S_mo_476917

theorem OMA.aux476917_5 {K : Type} [Field K] (g₁ g₂ g₃ : BPlus K) (u v : K × K) (w : K) :
    bMul (bMul g₁ g₂) g₃ = bMul g₁ (bMul g₂ g₃) ∧
    bMul bOne g₁ = g₁ ∧ bMul g₁ bOne = g₁ ∧
    bMul g₁ (bInv g₁) = bOne ∧ bMul (bInv g₁) g₁ = bOne ∧
    bAd g₁ (bBracket u v) = bBracket (bAd g₁ u) (bAd g₁ v) ∧
    bWedge (bAd g₁ u) (bAd g₁ v) = bAdWedge g₁ (bWedge u v) ∧
    bAdWedge (bMul g₁ g₂) w = bAdWedge g₁ (bAdWedge g₂ w) ∧
    bCocycle (bMul g₁ g₂) = bCocycle g₁ + bAdWedge g₁ (bCocycle g₂) := by
  obtain ⟨a1, b1, h1⟩ := g₁
  obtain ⟨a2, b2, h2⟩ := g₂
  obtain ⟨a3, b3, h3⟩ := g₃
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [bMul, BPlus.mk.injEq]
    refine ⟨by ring, ?_⟩
    field_simp
    ring
  · simp [bMul, bOne]
  · simp [bMul, bOne]
  · simp only [bMul, bOne, bInv, BPlus.mk.injEq]
    refine ⟨mul_inv_cancel₀ h1, ?_⟩
    rw [inv_inv]
    ring
  · simp only [bMul, bOne, bInv, BPlus.mk.injEq]
    refine ⟨inv_mul_cancel₀ h1, ?_⟩
    ring
  · simp only [bAd, bBracket, Prod.mk.injEq]
    refine ⟨trivial, ?_⟩
    ring
  · simp only [bAd, bWedge, bAdWedge]
    ring
  · simp only [bMul, bAdWedge]
    ring
  · simp only [bMul, bCocycle, bAdWedge]
    field_simp
    ring

theorem OMA.solution : type_of% @OMA.S_mo_476917.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro G W _ _ R r g₁ g₂
    simp only [sklyaninCoboundary]
    have : R.Ad g₁ (R.Ad g₂ r - r) = R.Ad g₁ (R.Ad g₂ r) - R.Ad g₁ r := by
      rw [sub_eq_add_neg, R.ad_add, R.ad_neg, ← sub_eq_add_neg]
    rw [this, R.ad_mul]
    abel
  · intro G W _ _ R c hc
    have h1 : c 1 = 0 := by
      have := hc 1 1
      rw [mul_one, R.ad_one] at this
      have h2 : c 1 + c 1 = c 1 + 0 := by rw [add_zero]; exact this.symm
      exact add_left_cancel h2
    refine ⟨h1, fun g => ?_⟩
    have := hc g⁻¹ g
    rw [inv_mul_cancel, h1] at this
    exact eq_neg_of_add_eq_zero_left this.symm
  · intro K _ u v w
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [bBracket, Prod.mk.injEq]
      exact ⟨trivial, by ring⟩
    · simp only [bBracket, Prod.mk.injEq]
      exact ⟨by ring, by ring⟩
    · simp only [bBracket, Prod.mk.injEq]
      exact ⟨by ring, by ring⟩
    · simp [bDelta]
    · simp [bDelta, bWedge]
    · simp only [bDelta, bBracket, bAdLie]
      ring
  · intro K _ _
    rintro ⟨r, hr⟩
    have := hr ((0 : K), (1 : K))
    simp [bDelta, bAdLie] at this
  · intro K _ g₁ g₂ g₃ u v w
    exact OMA.aux476917_5 g₁ g₂ g₃ u v w
  · intro K _ φ hφ h0 h1 g
    obtain ⟨a, b, ha⟩ := g
    have e : (⟨a, b, ha⟩ : BPlus K) = bMul ⟨a, 0, ha⟩ ⟨1, b / a, one_ne_zero⟩ := by
      simp only [bMul, BPlus.mk.injEq]
      refine ⟨by ring, ?_⟩
      field_simp
      ring
    rw [e, hφ, h0 a ha, h1]
    simp only [bAdWedge, bCocycle, bMul]
    field_simp
    ring
  · intro K _ a b f g h s t
    refine ⟨?_, ?_, ?_⟩
    · simp only [poissonB]
      ring
    · simp only [poissonB]
      ring
    · simp only [poissonB, poissonJet1]
      ring
  · intro K _ g₁ g₂ f h
    obtain ⟨a1, b1, h1⟩ := g₁
    obtain ⟨a2, b2, h2⟩ := g₂
    simp only [bMul, poissonProd, poissonB]
    field_simp
    ring
  · intro K _ a b
    simp [poissonB]
