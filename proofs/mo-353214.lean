-- Upstream: statements/mo-353214.lean (declaration OMA.S_mo_353214.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_353214
import Mathlib

open OMA.S_mo_353214

open CategoryTheory Limits in
theorem OMA.solution : type_of% @OMA.S_mo_353214.main := by
  intro C _ _ W X I _ z o a H h₀ h₁ hw Y e
  let P := W.Q.obj (⊤_ C)
  let τ0 : W.Q ⟶ W.Q ⋙ (Functor.const W.Localization).obj P :=
    { app := fun Z => W.Q.map (terminal.from Z)
      naturality := by
        intro Z Z' f
        simp only [Functor.comp_map, Functor.const_obj_map]
        rw [← W.Q.map_comp]
        congr 1
        exact Subsingleton.elim _ _ }
  let τ := Localization.liftNatTrans W.Q W W.Q (W.Q ⋙ (Functor.const W.Localization).obj P)
    (𝟭 _) ((Functor.const W.Localization).obj P) τ0
  have hτ : τ.app P = 𝟙 P := by
    have := Localization.liftNatTrans_app W.Q W W.Q (W.Q ⋙ (Functor.const W.Localization).obj P)
      (𝟭 _) ((Functor.const W.Localization).obj P) τ0 (⊤_ C)
    refine this.trans ?_
    simp only [τ0]
    have : terminal.from (⊤_ C) = 𝟙 _ := Subsingleton.elim _ _
    rw [this, W.Q.map_id]
    simp [Localization.Lifting.iso]
    rfl
  have key : ∀ φ : P ⟶ P, φ = 𝟙 P := by
    intro φ
    have := τ.naturality φ
    simp only [Functor.id_map, Functor.const_obj_map, hτ] at this
    simpa using this
  have hfst : IsIso (W.Q.map (prod.fst : X ⨯ I ⟶ X)) := W.Q_inverts _ hw
  have hs : W.Q.map (prod.lift (𝟙 X) (terminal.from X ≫ z)) =
      W.Q.map (prod.lift (𝟙 X) (terminal.from X ≫ o)) := by
    rw [← cancel_mono (W.Q.map (prod.fst : X ⨯ I ⟶ X)), ← W.Q.map_comp, ← W.Q.map_comp,
      prod.lift_fst, prod.lift_fst]
  have hX : W.Q.map (terminal.from X) ≫ W.Q.map a = 𝟙 _ := by
    rw [← W.Q.map_comp, ← h₁, W.Q.map_comp, ← hs, ← W.Q.map_comp, h₀, W.Q.map_id]
  refine ⟨⟨⟨W.Q.map a ≫ e.inv⟩, fun ψ => ?_⟩⟩
  have h1 : ψ ≫ e.hom ≫ W.Q.map (terminal.from X) = 𝟙 P := key _
  calc ψ = ψ ≫ (e.hom ≫ W.Q.map (terminal.from X)) ≫ (W.Q.map a ≫ e.inv) := by
        simp only [Category.assoc]
        rw [reassoc_of% hX]
        simp
    _ = W.Q.map a ≫ e.inv := by
        rw [← Category.assoc ψ, h1, Category.id_comp]
