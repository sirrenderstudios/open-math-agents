import OMAStatements.S_mo_123280
import Mathlib

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_123280.main := by
  intro C D _ _ L R₀ ε H
  refine ⟨?_, ?_⟩
  · refine ⟨fun Y Y' g => Classical.choose (H (R₀ Y) Y' (ε Y ≫ g)),
      fun Y Y' g => (Classical.choose_spec (H (R₀ Y) Y' (ε Y ≫ g))).1, ?_⟩
    intro Rmap hR
    funext Y Y' g
    exact (Classical.choose_spec (H (R₀ Y) Y' (ε Y ≫ g))).2 _ (hR Y Y' g)
  · let e : ∀ X Y, (L.obj X ⟶ Y) ≃ (X ⟶ R₀ Y) := fun X Y =>
      { toFun := fun f => Classical.choose (H X Y f)
        invFun := fun f' => L.map f' ≫ ε Y
        left_inv := fun f => (Classical.choose_spec (H X Y f)).1
        right_inv := fun f' => ((Classical.choose_spec (H X Y _)).2 f' rfl).symm }
    have he : ∀ X' X Y (f : X' ⟶ X) (g : L.obj X ⟶ Y),
        e X' Y (L.map f ≫ g) = f ≫ e X Y g := by
      intro X' X Y f g
      refine ((Classical.choose_spec (H X' Y _)).2 _ ?_).symm
      show L.map (f ≫ e X Y g) ≫ ε Y = L.map f ≫ g
      rw [L.map_comp, Category.assoc]
      exact congrArg (L.map f ≫ ·) (Classical.choose_spec (H X Y g)).1
    let adj := Adjunction.adjunctionOfEquivRight e he
    refine ⟨_, adj, fun Y => rfl, fun Y => ?_⟩
    have h2 : adj.counit.app Y = ε Y := by
      first
        | simp [adj, Adjunction.adjunctionOfEquivRight_counit_app, e]
        | (have h := adj.homEquiv_counit (R₀ Y) Y (𝟙 _)
           simp [adj, e] at h
           simpa using h.symm)
    exact heq_of_eq h2
