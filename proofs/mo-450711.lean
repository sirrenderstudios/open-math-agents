-- Upstream: statements/mo-450711.lean (declaration OMA.S_mo_450711.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_450711
import Mathlib

open OMA.S_mo_450711
open Module

theorem OMA.solution : type_of% @OMA.S_mo_450711.main := by
  intro U K H _ _ _ _ _ _ _ _ _ B C D g r₁ r₂ k d₁ d₂ hk hchi
  have hb : ∀ u x, block B C D (u, x) = (u + B x, C u + D x) := by
    intro u x
    simp [block]
  refine ⟨⟨fun hle => ?_, fun hD => ?_⟩, ?_⟩
  · let ψ : LinearMap.ker (block B C D) →ₗ[ℂ] K := (LinearMap.snd ℂ U K).comp (Submodule.subtype _)
    have hinj : Function.Injective ψ := by
      rintro ⟨⟨u1, x1⟩, h1⟩ ⟨⟨u2, x2⟩, h2⟩ h
      simp only [ψ, LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype,
        LinearMap.snd_apply] at h
      subst h
      rw [LinearMap.mem_ker, hb] at h1 h2
      have e1 := congrArg Prod.fst h1
      have e2 := congrArg Prod.fst h2
      simp only [Prod.fst_zero] at e1 e2
      have : u1 = u2 := by
        have := e1.trans e2.symm
        exact add_right_cancel this
      subst this
      rfl
    have hle' := LinearMap.finrank_le_finrank_of_injective hinj
    have heq : finrank ℂ (LinearMap.ker (block B C D)) = finrank ℂ K := by omega
    have hsurj : Function.Surjective ψ :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq).mp hinj
    ext x
    obtain ⟨⟨⟨u, x'⟩, hmem⟩, hx⟩ := hsurj x
    simp only [ψ, LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype,
      LinearMap.snd_apply] at hx
    subst hx
    rw [LinearMap.mem_ker, hb] at hmem
    have e1 := congrArg Prod.fst hmem
    have e2 := congrArg Prod.snd hmem
    simp only [Prod.fst_zero, Prod.snd_zero] at e1 e2
    have hu : u = - B x' := eq_neg_of_add_eq_zero_left e1
    subst hu
    simp only [map_neg] at e2
    rw [LinearMap.comp_apply]
    exact (neg_add_eq_zero.mp e2).symm
  · let φ : K →ₗ[ℂ] LinearMap.ker (block B C D) :=
      LinearMap.codRestrict _ ((LinearMap.inl ℂ U K).comp (-B) + LinearMap.inr ℂ U K) (by
        intro x
        rw [LinearMap.mem_ker]
        simp [block, hD])
    have hinj : Function.Injective φ := by
      intro x y h
      have := congrArg (fun z : LinearMap.ker (block B C D) => (z : U × K).2) h
      simpa [φ] using this
    have := LinearMap.finrank_le_finrank_of_injective hinj
    omega
  · rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    have : (k : ℤ) - chi g r₁ r₂ d₁ d₂ = finrank ℂ H := by rw [← hchi, hk]; ring
    rw [this]
    push_cast
    ring
