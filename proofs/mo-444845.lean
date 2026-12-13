-- Upstream: statements/mo-444845.lean (declaration OMA.S_mo_444845.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_444845
import Mathlib

open OMA.S_mo_444845 CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_444845.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro C D _ _ ι T T₁ T₂ u₁ u₂ h₁ h₂
    obtain ⟨f, hf⟩ := (h₁ T₂).2 u₂
    obtain ⟨g, hg⟩ := (h₂ T₁).2 u₁
    simp only at hf hg
    refine ⟨⟨f, g, ?_, ?_⟩, hf, hg⟩
    · apply (h₁ T₁).1
      simp only [Functor.map_comp]
      rw [← Category.assoc, hf, hg]
      simp
    · apply (h₂ T₂).1
      simp only [Functor.map_comp]
      rw [← Category.assoc, hg, hf]
      simp
  · intro C D _ _ ι _ _ X A
    constructor
    · intro f g h
      simp only [Category.id_comp] at h
      exact ι.map_injective h
    · intro g
      obtain ⟨f, hf⟩ := ι.map_surjective g
      exact ⟨f, by simp [hf]⟩
  · intro C D _ _ L ι adj T A
    have : (fun f : L.obj T ⟶ A => adj.unit.app T ≫ ι.map f) = adj.homEquiv T A := by
      funext f
      rw [Adjunction.homEquiv_unit]
    rw [this]
    exact (adj.homEquiv T A).bijective
  · intro C D _ _ ι T₁ T₂ P_C j₁ j₂ hPC T₁' T₂' P_D k₁ k₂ hPD u₁ u₂ h₁ h₂
    obtain ⟨u, ⟨hu1, hu2⟩, -⟩ := hPC (u₁ ≫ ι.map k₁) (u₂ ≫ ι.map k₂)
    refine ⟨u, hu1, hu2, ?_⟩
    intro A
    constructor
    · intro f f' h
      simp only at h
      have e1 : k₁ ≫ f = k₁ ≫ f' := by
        apply (h₁ A).1
        simp only [Functor.map_comp]
        rw [← Category.assoc, ← Category.assoc, ← hu1, Category.assoc, Category.assoc, h]
      have e2 : k₂ ≫ f = k₂ ≫ f' := by
        apply (h₂ A).1
        simp only [Functor.map_comp]
        rw [← Category.assoc, ← Category.assoc, ← hu2, Category.assoc, Category.assoc, h]
      obtain ⟨w, -, hw⟩ := hPD (k₁ ≫ f') (k₂ ≫ f')
      rw [hw f ⟨e1, e2⟩, hw f' ⟨rfl, rfl⟩]
    · intro g
      obtain ⟨f₁, hf₁⟩ := (h₁ A).2 (j₁ ≫ g)
      obtain ⟨f₂, hf₂⟩ := (h₂ A).2 (j₂ ≫ g)
      simp only at hf₁ hf₂
      obtain ⟨f, ⟨hfa, hfb⟩, -⟩ := hPD f₁ f₂
      refine ⟨f, ?_⟩
      simp only
      obtain ⟨w, -, hw⟩ := hPC (j₁ ≫ g) (j₂ ≫ g)
      rw [hw g ⟨rfl, rfl⟩]
      apply hw
      constructor
      · rw [← Category.assoc, hu1, Category.assoc, ← Functor.map_comp, hfa, hf₁]
      · rw [← Category.assoc, hu2, Category.assoc, ← Functor.map_comp, hfb, hf₂]
  · intro C D _ _ ι T T' u
    constructor
    · intro h A
      constructor
      · intro f g hfg
        have := congrArg Quiver.Hom.unop hfg
        simp only [Functor.op_map, unop_comp, Quiver.Hom.unop_op] at this
        exact Quiver.Hom.unop_inj ((h A.unop).1 this)
      · intro g
        obtain ⟨f, hf⟩ := (h A.unop).2 g.unop
        refine ⟨f.op, ?_⟩
        apply Quiver.Hom.unop_inj
        simpa using hf
    · intro h A
      constructor
      · intro f g hfg
        have := (h (Opposite.op A)).1 (a₁ := f.op) (a₂ := g.op) (by
          apply Quiver.Hom.unop_inj
          simpa using hfg)
        exact Quiver.Hom.op_inj this
      · intro g
        obtain ⟨f, hf⟩ := (h (Opposite.op A)).2 g.op
        refine ⟨f.unop, ?_⟩
        have := congrArg Quiver.Hom.unop hf
        simpa using this
  · intro C D _ _ ι T A zC twoC zD twoD hz htwo htf α hα h2
    rintro ⟨T', u, hu⟩
    obtain ⟨f, hf⟩ := (hu A).2 α
    simp only at hf
    apply hα
    have : twoD T' f = zD T' := by
      apply (hu A).1
      simp only
      rw [htwo, hf, h2, hz]
    rw [← hf, htf T' f this, hz]
