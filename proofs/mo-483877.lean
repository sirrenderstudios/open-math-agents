-- Upstream: statements/mo-483877.lean (declaration OMA.S_mo_483877.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_483877
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Action.Hom
import Mathlib

namespace OMA.S_mo_483877

theorem p1 : ∀ {Γ M P : Type} [Group Γ] [Group M] [Group P]
        [MulDistribMulAction Γ M] [MulDistribMulAction Γ P]
        (j : M →* P) (r : P →* M),
      IsEquivariant Γ j →
      IsEquivariant Γ r →
      (∀ m : M, r (j m) = m) →
      ∀ a b : Γ → M, IsCocycle a → IsCocycle b →
        Cohomologous (j ∘ a) (j ∘ b) → Cohomologous a b := by
  intro Γ M P _ _ _ _ _ j r _ hr hrj a b _ _ ⟨p, hp⟩
  refine ⟨r p, fun σ => ?_⟩
  have e := congrArg r (hp σ)
  simp only [Function.comp, map_mul, map_inv, hrj, hr σ p] at e
  exact e

theorem p2 : ∀ {Γ P G : Type} [Group Γ] [Group P] [Group G]
        [MulDistribMulAction Γ P] [MulDistribMulAction Γ G]
        (ι : P →* G),
      Function.Injective ι →
      IsEquivariant Γ ι →
      ∀ a b : Γ → P, IsCocycle a → IsCocycle b →
        HasBruhatLifting ι a →
        Cohomologous (ι ∘ a) (ι ∘ b) → Cohomologous a b := by
  intro Γ P G _ _ _ _ _ ι hinj hι a b _ _ hB ⟨g, hg⟩
  have hsg : ∀ σ : Γ, σ • g = (ι (a σ))⁻¹ * g * ι (b σ) := by
    intro σ
    have := hg σ
    simp only [Function.comp] at this
    rw [this]
    group
  obtain ⟨p0, hp0⟩ := hB g (fun σ => ⟨b σ * (a σ)⁻¹, by
    simp only [twistedAct, Function.comp, hsg σ, map_mul, map_inv]
    group⟩)
  refine ⟨p0⁻¹, fun σ => ?_⟩
  have e := hp0 σ
  simp only [twistedAct, Function.comp, smul_mul', hsg σ, hι σ p0] at e
  have e2 : ι (b σ * σ • p0) = ι (p0 * a σ) := by
    rw [map_mul, map_mul]
    have : ι (a σ) * ((ι (a σ))⁻¹ * g * ι (b σ) * ι (σ • p0)) * (ι (a σ))⁻¹ = g * ι p0 := by
      rw [hι σ p0]; exact e
    have h3 : g * (ι (b σ) * ι (σ • p0)) = g * (ι p0 * ι (a σ)) := by
      calc g * (ι (b σ) * ι (σ • p0))
          = ι (a σ) * ((ι (a σ))⁻¹ * g * ι (b σ) * ι (σ • p0)) * (ι (a σ))⁻¹ * ι (a σ) := by group
        _ = g * ι p0 * ι (a σ) := by rw [this]
        _ = g * (ι p0 * ι (a σ)) := by group
    exact mul_left_cancel h3
  have e3 := hinj e2
  rw [smul_inv']
  calc b σ = b σ * σ • p0 * (σ • p0)⁻¹ := by group
    _ = p0 * a σ * (σ • p0)⁻¹ := by rw [e3]
    _ = p0⁻¹⁻¹ * a σ * (σ • p0)⁻¹ := by rw [inv_inv]

theorem p3 : ∀ {Γ M P G : Type} [Group Γ] [Group M] [Group P] [Group G]
        [MulDistribMulAction Γ M] [MulDistribMulAction Γ P] [MulDistribMulAction Γ G]
        (j : M →* P) (r : P →* M) (ι : P →* G),
      Function.Injective ι →
      IsEquivariant Γ j →
      IsEquivariant Γ r →
      IsEquivariant Γ ι →
      (∀ m : M, r (j m) = m) →
      ∀ a b : Γ → M, IsCocycle a → IsCocycle b →
        HasBruhatLifting ι (j ∘ a) →
        Cohomologous ((ι.comp j) ∘ a) ((ι.comp j) ∘ b) → Cohomologous a b := by
  intro Γ M P G _ _ _ _ _ _ _ j r ι hinj hj hr hι hrj a b ha hb hB hc
  have cj : ∀ c : Γ → M, IsCocycle c → IsCocycle (j ∘ c) := by
    intro c hc σ τ
    simp only [Function.comp]
    rw [hc σ τ, map_mul, hj σ (c τ)]
  apply p1 j r hj hr hrj a b ha hb
  exact p2 ι hinj hι (j ∘ a) (j ∘ b) (cj a ha) (cj b hb) hB hc

theorem p4 : ∀ {K : Type} [Field K] [DecidableEq K],
      (∀ X Y : Mat2 K, IsBorel2 X → IsBorel2 Y →
        IsGL2 X ∧ IsTorus2 (borelProj X) ∧
          borelProj (mat2Mul X Y) = mat2Mul (borelProj X) (borelProj Y)) ∧
      (∀ T : Mat2 K, IsTorus2 T → IsBorel2 T ∧ borelProj T = T) ∧
      (∀ X : Mat2 K, IsBorel2 X →
        ∃ T U : Mat2 K, IsTorus2 T ∧ IsUnip2 U ∧ X = mat2Mul T U) ∧
      (∀ x y : K, x ≠ 0 ∨ y ≠ 0 →
        ∃ g : Mat2 K, IsGL2 g ∧ g.a = x ∧ g.c = y) := by
  intro K _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨xa, xb, xc, xd⟩ ⟨ya, yb, yc, yd⟩ ⟨hxc, hxa, hxd⟩ ⟨hyc, hya, hyd⟩
    simp only at hxc hxa hxd hyc hya hyd
    subst hxc hyc
    refine ⟨?_, ⟨rfl, rfl, hxa, hxd⟩, ?_⟩
    · simp only [IsGL2, mat2Det]
      simp [hxa, hxd]
    · simp [borelProj, mat2Mul]
  · rintro ⟨ta, tb, tc, td⟩ ⟨hb, hc, ha, hd⟩
    simp only at hb hc ha hd
    subst hb hc
    exact ⟨⟨rfl, ha, hd⟩, rfl⟩
  · rintro ⟨xa, xb, xc, xd⟩ ⟨hxc, hxa, hxd⟩
    simp only at hxc hxa hxd
    subst hxc
    refine ⟨⟨xa, 0, 0, xd⟩, ⟨1, xb / xa, 0, 1⟩, ⟨rfl, rfl, hxa, hxd⟩, ⟨rfl, rfl, rfl⟩, ?_⟩
    simp only [mat2Mul, Mat2.mk.injEq]
    refine ⟨by ring, ?_, by ring, by ring⟩
    field_simp
    ring
  · intro x y h
    by_cases hx : x = 0
    · have hy : y ≠ 0 := h.resolve_left (not_not.mpr hx)
      refine ⟨⟨x, 1, y, 0⟩, ?_, rfl, rfl⟩
      simp only [IsGL2, mat2Det]
      simpa using hy
    · refine ⟨⟨x, 0, y, 1⟩, ?_, rfl, rfl⟩
      simp only [IsGL2, mat2Det]
      simpa using hx

theorem p5 : ∀ {K : Type} [Field K] (σ : K → K),
      (2 : K) ≠ 0 →
      (∀ x y : K, σ (x + y) = σ x + σ y) →
      (∀ x y : K, σ (x * y) = σ x * σ y) →
      σ 1 = 1 →
      (∀ x : K, σ (σ x) = x) →
      ∀ u : K, u + σ u = 0 → ∃ v : K, u = v - σ v := by
  intro K _ σ h2 hadd hmul h1 _ u hu
  have s2 : σ 2 = 2 := by
    rw [show (2 : K) = 1 + 1 by norm_num, hadd, h1]
  have shalf : σ (1 / 2) = 1 / 2 := by
    have : σ (1 / 2) * 2 = 1 := by
      have e : σ (1 / 2) * σ 2 = 1 := by rw [← hmul, div_mul_cancel₀ _ h2, h1]
      rwa [s2] at e
    field_simp
    linear_combination this
  refine ⟨u * (1 / 2), ?_⟩
  rw [hmul, shalf]
  have : σ u = -u := by linear_combination hu
  rw [this]
  field_simp
  ring

end OMA.S_mo_483877

open OMA.S_mo_483877 in
theorem OMA.solution : type_of% @OMA.S_mo_483877.main := ⟨p1, p2, p3, p4, p5⟩
