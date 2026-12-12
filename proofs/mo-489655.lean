-- Upstream: statements/mo-489655.lean (declaration OMA.S_mo_489655.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_489655
import Mathlib

namespace OMA.S_mo_489655

section SB
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem sb_h (Γ : E → E →L[ℝ] E →L[ℝ] E) (W : E → E) (x v : E)
    (hΓ : DifferentiableAt ℝ Γ x) (hW : DifferentiableAt ℝ W x) (a b : E) :
    fderiv ℝ (horizLift Γ W) (x, v) (a, b) = (fderiv ℝ W x a,
      -(fderiv ℝ Γ x a (W x) v + Γ x (fderiv ℝ W x a) v + Γ x (W x) b)) := by
  have h1 : HasFDerivAt (fun p : E × E => W p.1) ((fderiv ℝ W x).comp (ContinuousLinearMap.fst ℝ E E)) (x, v) :=
    hW.hasFDerivAt.comp (x, v) (hasFDerivAt_fst (𝕜 := ℝ) (p := (x, v)))
  have hg :=
    HasFDerivAt.comp (x, v) (g := Γ) hΓ.hasFDerivAt (hasFDerivAt_fst (𝕜 := ℝ) (p := (x, v)))
  have h2 := (hg.clm_apply h1).clm_apply (hasFDerivAt_snd (p := (x, v)))
  have hh : HasFDerivAt (horizLift Γ W) _ (x, v) := h1.prodMk h2.neg
  rw [hh.fderiv]
  simp
  abel

theorem sb_v (W : E → E) (x v : E) (hW : DifferentiableAt ℝ W x) (a b : E) :
    fderiv ℝ (vertLift W) (x, v) (a, b) = (0, fderiv ℝ W x a) := by
  have h1 : HasFDerivAt (fun p : E × E => W p.1) ((fderiv ℝ W x).comp (ContinuousLinearMap.fst ℝ E E)) (x, v) :=
    hW.hasFDerivAt.comp (x, v) (hasFDerivAt_fst (𝕜 := ℝ) (p := (x, v)))
  have hh := (hasFDerivAt_const (0 : E) (x, v)).prodMk h1
  have : vertLift W = fun p : E × E => ((0 : E), W p.1) := rfl
  rw [this, hh.fderiv]
  simp

theorem sb_c (Γ : E → E →L[ℝ] E →L[ℝ] E) (Y Z : E → E) (x : E)
    (hΓ : DifferentiableAt ℝ Γ x) (hY : DifferentiableAt ℝ Y x) (hZ : DifferentiableAt ℝ Z x)
    (hZ1 : DifferentiableAt ℝ (fderiv ℝ Z) x) (a : E) :
    fderiv ℝ (covDeriv Γ Y Z) x a = fderiv ℝ (fderiv ℝ Z) x a (Y x) + fderiv ℝ Z x (fderiv ℝ Y x a)
      + (fderiv ℝ Γ x a (Y x) (Z x) + Γ x (fderiv ℝ Y x a) (Z x) + Γ x (Y x) (fderiv ℝ Z x a)) := by
  have h1 := hZ1.hasFDerivAt.clm_apply hY.hasFDerivAt
  have h2 := (hΓ.hasFDerivAt.clm_apply hY.hasFDerivAt).clm_apply hZ.hasFDerivAt
  have hh : HasFDerivAt (covDeriv Γ Y Z) _ x := h1.add h2
  rw [hh.fderiv]
  simp
  abel

end SB

theorem sb_main : type_of% @main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro E _ _
    have hJ : ∀ a b : E, almostTangentJ E (a, b) = (0, a) := fun a b => rfl
    have hV : ∀ p : E × E, p ∈ verticalSubspace E ↔ p.1 = 0 := fun p => by
      simp [verticalSubspace, tauPush]
    have hKJ : ∀ K : E × E →ₗ[ℝ] E, K.comp (almostTangentJ E : E × E →ₗ[ℝ] E × E) =
        (tauPush E : E × E →ₗ[ℝ] E) → ∀ u, K (0, u) = u := by
      intro K hK u
      have := LinearMap.congr_fun hK (u, 0)
      simpa [hJ, tauPush] using this
    have hcompl : ∀ K : E × E →ₗ[ℝ] E, (∀ u, K (0, u) = u) →
        IsCompl (LinearMap.ker K) (verticalSubspace E) := by
      intro K hK
      constructor
      · rw [Submodule.disjoint_def]
        rintro ⟨a, b⟩ h1 h2
        rw [hV] at h2; simp only at h2; subst h2
        rw [LinearMap.mem_ker, hK] at h1; simp [h1]
      · rw [codisjoint_iff, Submodule.eq_top_iff']
        rintro ⟨a, b⟩
        rw [Submodule.mem_sup]
        refine ⟨(a, b) - (0, K (a, b)), ?_, (0, K (a, b)), (hV _).2 rfl, by simp⟩
        rw [LinearMap.mem_ker, map_sub, hK, sub_self]
    refine ⟨?_, ?_, ?_, fun K hK => hcompl K (hKJ K hK), ?_⟩
    · refine ContinuousLinearMap.ext fun p => ?_
      simp [almostTangentJ]
    · ext p
      simp only [LinearMap.mem_range, hV]
      constructor
      · rintro ⟨q, rfl⟩
        simp [almostTangentJ]
      · intro h
        obtain ⟨a, b⟩ := p
        simp only at h
        subst h
        exact ⟨(b, 0), by simp [hJ]⟩
    · ext ⟨a, b⟩
      simp [almostTangentJ, verticalSubspace, tauPush]
    · intro H hH
      have hc : IsCompl (verticalSubspace E) H := hH.symm
      let P := (verticalSubspace E).linearProjOfIsCompl H hc
      let K0 : E × E →ₗ[ℝ] E := (LinearMap.snd ℝ E E).comp ((verticalSubspace E).subtype.comp P)
      have hK0 : ∀ u, K0 (0, u) = u := by
        intro u
        have hm : ((0 : E), u) ∈ verticalSubspace E := (hV _).2 rfl
        have : P ((⟨_, hm⟩ : verticalSubspace E) : E × E) = ⟨_, hm⟩ :=
          Submodule.linearProjOfIsCompl_apply_left hc ⟨_, hm⟩
        simp only [K0, LinearMap.comp_apply]
        rw [show ((0 : E), u) = ((⟨_, hm⟩ : verticalSubspace E) : E × E) from rfl, this]
        rfl
      have hH0 : H ≤ LinearMap.ker K0 := by
        intro h hh
        rw [LinearMap.mem_ker]
        have : P ((⟨h, hh⟩ : H) : E × E) = 0 := Submodule.linearProjOfIsCompl_apply_right hc ⟨h, hh⟩
        simp only [K0, LinearMap.comp_apply]
        rw [show h = ((⟨h, hh⟩ : H) : E × E) from rfl, this]
        rfl
      have huniq : ∀ K1 K2 : E × E →ₗ[ℝ] E, (∀ u, K1 (0, u) = u) → (∀ u, K2 (0, u) = u) →
          H ≤ LinearMap.ker K1 → H ≤ LinearMap.ker K2 → K1 = K2 := by
        intro K1 K2 h1 h2 k1 k2
        refine LinearMap.ext fun p => ?_
        have hp : p ∈ H ⊔ verticalSubspace E := by rw [hH.sup_eq_top]; trivial
        obtain ⟨h, hh, ⟨w1, w2⟩, hw, rfl⟩ := Submodule.mem_sup.1 hp
        rw [hV] at hw; simp only at hw; subst hw
        rw [map_add, map_add, LinearMap.mem_ker.1 (k1 hh), LinearMap.mem_ker.1 (k2 hh), h1, h2]
      have hdec : ∀ K : E × E →ₗ[ℝ] E, (∀ u, K (0, u) = u) → H ≤ LinearMap.ker K →
          LinearMap.ker K = H := by
        intro K h1 k1
        refine le_antisymm (fun p hp => ?_) k1
        have hp' : p ∈ H ⊔ verticalSubspace E := by rw [hH.sup_eq_top]; trivial
        obtain ⟨h, hh, ⟨w1, w2⟩, hw, rfl⟩ := Submodule.mem_sup.1 hp'
        rw [hV] at hw; simp only at hw; subst hw
        rw [LinearMap.mem_ker, map_add, LinearMap.mem_ker.1 (k1 hh), h1, zero_add] at hp
        subst hp
        convert hh using 1
        ext <;> simp
      refine ⟨K0, ⟨?_, hdec K0 hK0 hH0⟩, ?_⟩
      · refine LinearMap.ext fun p => ?_
        obtain ⟨a, b⟩ := p
        simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, hJ]
        rw [hK0]
        rfl
      · rintro K ⟨hK, hker⟩
        exact huniq K K0 (hKJ K hK) hK0 hker.ge hH0
  · intro E _ _ Γ X p W
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ContinuousLinearMap.ext fun q => ?_
      simp [dombrowskiK, almostTangentJ, tauPush]
    · simp [tauPush, vertLift]
    · simp [dombrowskiK, vertLift]
    · simp [tauPush, horizLift]
    · simp [dombrowskiK, horizLift]
    · ext <;> simp [dombrowskiK, horizLift, vertLift, tauPush]
  · intro E _ _ Γ γ hγ hs
    have h1 : DifferentiableAt ℝ (fderiv ℝ γ) (0, 0) :=
      (hγ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have hsym := hγ.isSymmSndFDerivAt (by simp)
    have hS : fderiv ℝ (partialS γ) (0, 0) (0, 1) = fderiv ℝ (fderiv ℝ γ) (0, 0) (0, 1) (1, 0) := by
      have h : HasFDerivAt (partialS γ) _ (0, 0) :=
        h1.hasFDerivAt.clm_apply (hasFDerivAt_const ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), (0 : ℝ)))
      rw [h.fderiv]; simp
    have hT : fderiv ℝ (partialT γ) (0, 0) (1, 0) = fderiv ℝ (fderiv ℝ γ) (0, 0) (1, 0) (0, 1) := by
      have h : HasFDerivAt (partialT γ) _ (0, 0) :=
        h1.hasFDerivAt.clm_apply (hasFDerivAt_const ((0 : ℝ), (1 : ℝ)) ((0 : ℝ), (0 : ℝ)))
      rw [h.fderiv]; simp
    rw [hS, hT, hsym (0, 1) (1, 0), hs (partialT γ (0, 0))]
    simp [dombrowskiK]
  · intro E _ _ Γ X Y Z x v hΓ hX hY hZ hv
    subst hv
    have hZd : DifferentiableAt ℝ Z x := hZ.differentiableAt (by norm_num)
    have hZ1 : DifferentiableAt ℝ (fderiv ℝ Z) x :=
      (hZ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have hsym := hZ.isSymmSndFDerivAt (by simp)
    have hR : riemannCurv Γ X Y Z x = fderiv ℝ Γ x (X x) (Y x) (Z x) - fderiv ℝ Γ x (Y x) (X x) (Z x)
        + Γ x (X x) (Γ x (Y x) (Z x)) - Γ x (Y x) (Γ x (X x) (Z x)) := by
      simp only [riemannCurv, covDeriv, lieBracket]
      rw [sb_c Γ Y Z x hΓ hY hZd hZ1, sb_c Γ X Z x hΓ hX hZd hZ1, hsym (X x) (Y x)]
      simp only [map_add, map_sub, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply]
      abel
    have hHH : lieBracket (horizLift Γ X) (horizLift Γ Y) (x, Z x) = (lieBracket X Y x,
        -(Γ x (lieBracket X Y x) (Z x)) - riemannCurv Γ X Y Z x) := by
      rw [hR]
      simp only [lieBracket]
      rw [show horizLift Γ X (x, Z x) = (X x, -Γ x (X x) (Z x)) from rfl,
        show horizLift Γ Y (x, Z x) = (Y x, -Γ x (Y x) (Z x)) from rfl,
        sb_h Γ X x _ hΓ hX, sb_h Γ Y x _ hΓ hY]
      ext
      · simp
      · simp only [Prod.snd_sub, map_add, map_sub, map_neg, ContinuousLinearMap.add_apply,
          ContinuousLinearMap.sub_apply, ContinuousLinearMap.neg_apply]
        abel
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [lieBracket, vertLift]
      rw [sb_v X x _ hX, sb_v Y x _ hY]
      simp
    · rw [hHH]; rfl
    · simp only [lieBracket]
      rw [show vertLift Y (x, Z x) = (0, Y x) from rfl,
        show horizLift Γ X (x, Z x) = (X x, -Γ x (X x) (Z x)) from rfl, sb_v Y x _ hY, sb_h Γ X x _ hΓ hX]
      ext
      · simp [vertLift]
      · simp [vertLift, covDeriv]
    · rw [hHH]
      simp [dombrowskiK]
      try abel
    · rw [hHH]
      ext
      · simp [horizLift, vertLift]
      · simp [horizLift, vertLift]; try abel


end OMA.S_mo_489655

theorem OMA.solution : type_of% @OMA.S_mo_489655.main := OMA.S_mo_489655.sb_main
