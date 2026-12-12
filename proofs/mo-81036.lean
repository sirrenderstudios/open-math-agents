-- Upstream: statements/mo-81036.lean (declaration OMA.S_mo_81036.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_81036
import Mathlib

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_81036.main := by
  intro C _
  let r : FreeMonoid (Σ X Y : C, X ⟶ Y) → FreeMonoid (Σ X Y : C, X ⟶ Y) → Prop := fun a b =>
    (∃ X : C, a = FreeMonoid.of ⟨X, X, 𝟙 X⟩ ∧ b = 1) ∨
    (∃ (X Y Z : C) (f : X ⟶ Y) (g : Y ⟶ Z),
      a = FreeMonoid.of ⟨X, Z, f ≫ g⟩ ∧ b = FreeMonoid.of ⟨Y, Z, g⟩ * FreeMonoid.of ⟨X, Y, f⟩)
  let c := conGen r
  let η : C ⥤ SingleObj c.Quotient :=
    { obj := fun _ => SingleObj.star _
      map := fun {X Y} f => (c.mk' (FreeMonoid.of ⟨X, Y, f⟩) : c.Quotient)
      map_id := fun X => (Con.eq c).2 (ConGen.Rel.of _ _ (Or.inl ⟨X, rfl, rfl⟩))
      map_comp := fun {X Y Z} f g => by
        show (c.mk' (FreeMonoid.of ⟨X, Z, f ≫ g⟩) : c.Quotient) =
          (c.mk' (FreeMonoid.of ⟨Y, Z, g⟩) : c.Quotient) * c.mk' (FreeMonoid.of ⟨X, Y, f⟩)
        rw [← map_mul]
        exact (Con.eq c).2 (ConGen.Rel.of _ _ (Or.inr ⟨X, Y, Z, f, g, rfl, rfl⟩)) }
  refine ⟨c.Quotient, inferInstance, η, fun M _ F => ?_⟩
  let ψ : FreeMonoid (Σ X Y : C, X ⟶ Y) →* M := FreeMonoid.lift fun p => (F.map p.2.2 : M)
  have h : c ≤ Con.ker ψ := Con.conGen_le.2 fun a b hab => by
    rw [Con.ker_rel]
    rcases hab with ⟨X, rfl, rfl⟩ | ⟨X, Y, Z, f, g, rfl, rfl⟩
    · simp only [ψ, FreeMonoid.lift_eval_of, map_one, F.map_id]
      rfl
    · simp only [ψ, FreeMonoid.lift_eval_of, map_mul, F.map_comp]
      rfl
  refine ⟨c.lift ψ h, fun f => ?_, fun φ hφ => Con.lift_unique h φ (FreeMonoid.hom_eq fun p => ?_)⟩
  · show c.lift ψ h (c.mk' _) = _
    rw [Con.lift_mk']
    simp only [ψ, FreeMonoid.lift_eval_of]
  · rcases p with ⟨X, Y, f⟩
    rw [MonoidHom.comp_apply]
    simp only [ψ, FreeMonoid.lift_eval_of]
    exact hφ f
