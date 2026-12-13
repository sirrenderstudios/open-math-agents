-- Upstream: statements/mo-390379.lean (declaration OMA.S_mo_390379.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_390379
import Mathlib

open OMA.S_mo_390379 CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_390379.main := by
  intro 𝒮 _ 𝒳 _ p hiso S s
  have hlift : ∀ g : StackAut p S s,
      g.1.1.hom = eqToHom s.2.symm ≫ p.map g.1.2.hom ≫ eqToHom s.2 := by
    intro g
    have := g.2
    exact IsHomLift.fac p g.1.1.hom g.1.2.hom
  refine ⟨⟨{ toFun := fun g => g.1.2
             invFun := fun ψ => ⟨((eqToIso s.2).symm ≪≫ p.mapIso ψ ≪≫ eqToIso s.2, ψ),
               (inferInstance :
                 p.IsHomLift (eqToHom s.2.symm ≫ p.map ψ.hom ≫ eqToHom s.2) ψ.hom)⟩
             left_inv := fun g => Subtype.ext (Prod.ext (Iso.ext (hlift g).symm) rfl)
             right_inv := fun ψ => rfl
             map_mul' := fun g h => rfl }⟩, ?_, ?_, ?_, ?_⟩
  · refine ⟨{ toFun := fun g => g.1.1, map_one' := rfl, map_mul' := fun _ _ => rfl },
      fun g => rfl, ?_⟩
    refine ⟨{ toFun := fun α => ⟨(1, ⟨α.hom.1, α.inv.1, congrArg Subtype.val α.hom_inv_id,
                congrArg Subtype.val α.inv_hom_id⟩), α.hom.2⟩
              map_one' := Subtype.ext (Prod.ext rfl (Iso.ext rfl))
              map_mul' := fun α β => Subtype.ext (Prod.ext (mul_one 1).symm (Iso.ext rfl)) },
      ?_, ?_⟩
    · intro α β h
      apply Iso.ext
      apply Subtype.ext
      exact congrArg (fun g : StackAut p S s => g.1.2.hom) h
    · intro g
      constructor
      · intro hg
        obtain ⟨⟨φ, ψ⟩, h⟩ := g
        change φ = 1 at hg
        subst hg
        have hinv : p.IsHomLift (𝟙 S) ψ.inv := by
          have key : ∀ ψ' : s.1 ≅ s.1, p.IsHomLift (𝟙 S) ψ'.hom →
              p.IsHomLift (𝟙 S) ψ'.inv := by
            intro ψ' h'
            have := h'
            infer_instance
          exact key ψ h
        refine ⟨⟨(⟨ψ.hom, h⟩ : {f : s.1 ⟶ s.1 // p.IsHomLift (𝟙 S) f}),
          (⟨ψ.inv, hinv⟩ : {f : s.1 ⟶ s.1 // p.IsHomLift (𝟙 S) f}),
          Subtype.ext ψ.hom_inv_id, Subtype.ext ψ.inv_hom_id⟩, ?_⟩
        exact Subtype.ext (Prod.ext rfl (Iso.ext rfl))
      · rintro ⟨α, rfl⟩
        rfl
  · exact fun φ ψ => hiso φ ψ.1 ψ.2
  · intro φ ψ₁ ψ₂
    have hφ : IsIso φ.hom := ⟨⟨φ.inv, φ.hom_inv_id, φ.inv_hom_id⟩⟩
    have h1 : IsIso ψ₁.1 := hiso φ ψ₁.1 ψ₁.2
    have h2 : IsIso ψ₂.1 := hiso φ ψ₂.1 ψ₂.2
    have := ψ₁.2
    have := ψ₂.2
    have l1 : p.IsHomLift (𝟙 S) (ψ₂.1 ≫ inv ψ₁.1) := by
      have : p.IsHomLift (φ.hom ≫ inv φ.hom) (ψ₂.1 ≫ inv ψ₁.1) := inferInstance
      rwa [IsIso.hom_inv_id] at this
    have l2 : p.IsHomLift (𝟙 S) (ψ₁.1 ≫ inv ψ₂.1) := by
      have : p.IsHomLift (φ.hom ≫ inv φ.hom) (ψ₁.1 ≫ inv ψ₂.1) := inferInstance
      rwa [IsIso.hom_inv_id] at this
    refine ⟨⟨(⟨ψ₂.1 ≫ inv ψ₁.1, l1⟩ : {f : s.1 ⟶ s.1 // p.IsHomLift (𝟙 S) f}),
      (⟨ψ₁.1 ≫ inv ψ₂.1, l2⟩ : {f : s.1 ⟶ s.1 // p.IsHomLift (𝟙 S) f}),
      Subtype.ext ?_, Subtype.ext ?_⟩, ?_, ?_⟩
    · show (ψ₂.1 ≫ inv ψ₁.1) ≫ (ψ₁.1 ≫ inv ψ₂.1) = 𝟙 _
      simp
    · show (ψ₁.1 ≫ inv ψ₂.1) ≫ (ψ₂.1 ≫ inv ψ₁.1) = 𝟙 _
      simp
    · show (ψ₂.1 ≫ inv ψ₁.1) ≫ ψ₁.1 = ψ₂.1
      simp
    · intro α' hα'
      apply Iso.ext
      apply Subtype.ext
      show α'.hom.1 = ψ₂.1 ≫ inv ψ₁.1
      rw [← hα']
      simp
  · intro T t U
    have hone : ∀ pt : FiberProdPt p s t U,
        (⟨pt.1, pt.2.1 ≫ (1 : StackAut p S s).1.2.hom, pt.2.2⟩ :
          FiberProdPt p s t U) = pt := by
      intro pt
      obtain ⟨x, f, k⟩ := pt
      show (⟨x, f ≫ 𝟙 _, k⟩ : FiberProdPt p s t U) = ⟨x, f, k⟩
      rw [Category.comp_id]
    have hmul : ∀ (g h : StackAut p S s)
        (pt : FiberProdPt p s t U),
        (⟨pt.1, pt.2.1 ≫ (g * h).1.2.hom, pt.2.2⟩ :
          FiberProdPt p s t U) =
          ⟨pt.1, (pt.2.1 ≫ h.1.2.hom) ≫ g.1.2.hom, pt.2.2⟩ := by
      intro g h pt
      obtain ⟨x, f, k⟩ := pt
      show (⟨x, f ≫ (h.1.2.hom ≫ g.1.2.hom), k⟩ :
        FiberProdPt p s t U) = ⟨x, (f ≫ h.1.2.hom) ≫ g.1.2.hom, k⟩
      rw [Category.assoc]
    have hcompat : ∀ (g : StackAut p S s)
        (pt₁ pt₂ : FiberProdPt p s t U),
        fiberProdRel p s t U pt₁ pt₂ →
        fiberProdRel p s t U
          ⟨pt₁.1, pt₁.2.1 ≫ g.1.2.hom, pt₁.2.2⟩ ⟨pt₂.1, pt₂.2.1 ≫ g.1.2.hom, pt₂.2.2⟩ := by
      rintro g pt₁ pt₂ ⟨ι, h₁, h₂⟩
      refine ⟨ι, ?_, h₂⟩
      show ι.hom.1 ≫ (pt₂.2.1 ≫ g.1.2.hom) = pt₁.2.1 ≫ g.1.2.hom
      rw [← Category.assoc, h₁]
    refine ⟨{ smul := fun g pt => ⟨pt.1, pt.2.1 ≫ g.1.2.hom, pt.2.2⟩
              one_smul := hone
              mul_smul := hmul },
      fun g pt => ⟨rfl, ?_⟩, ?_⟩
    · simp [hlift g]
    · refine ⟨{ smul := fun g q => Quotient.lift
                  (fun pt : FiberProdPt p s t U =>
                    Quotient.mk (fiberProdSetoid p s t U)
                      ⟨pt.1, pt.2.1 ≫ g.1.2.hom, pt.2.2⟩)
                  (fun pt₁ pt₂ hr => Quotient.sound (hcompat g pt₁ pt₂ hr)) q
                one_smul := fun q => Quotient.inductionOn q
                  (fun pt => congrArg (Quotient.mk _) (hone pt))
                mul_smul := fun g h q => Quotient.inductionOn q
                  (fun pt => congrArg (Quotient.mk _) (hmul g h pt)) },
        fun g pt => rfl⟩
