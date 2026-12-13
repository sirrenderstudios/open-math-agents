-- Upstream: statements/mo-382250.lean (declaration OMA.S_mo_382250.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_382250
import Mathlib

open OMA.S_mo_382250 CategoryTheory CategoryTheory.Limits Opposite

universe u v u'

namespace OMA.Aux382250

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v} D]
  [HasLimitsOfSize.{v, max u v} D]

noncomputable def E (QCoh : Cᵒᵖ ⥤ D) (Z : D) (X : Cᵒᵖ ⥤ Type v) :
    (Z ⟶ qcohPrestack QCoh X) ≃ (X ⟶ (QCoh ⋙ coyoneda.obj (op Z))) where
  toFun f :=
    { app := fun S => TypeCat.ofHom
        (fun x => f ≫ limit.π (CategoryOfElements.π X ⋙ QCoh) ⟨S, x⟩)
      naturality := fun S S' g => by
        apply ConcreteCategory.hom_ext
        intro x
        have := limit.w (CategoryOfElements.π X ⋙ QCoh)
          (j := ⟨S, x⟩) (j' := ⟨S', X.map g x⟩) ⟨g, rfl⟩
        show f ≫ limit.π (CategoryOfElements.π X ⋙ QCoh) ⟨S', X.map g x⟩ =
          (f ≫ limit.π (CategoryOfElements.π X ⋙ QCoh) ⟨S, x⟩) ≫ QCoh.map g
        rw [Category.assoc, ← this]
        rfl }
  invFun α := limit.lift (CategoryOfElements.π X ⋙ QCoh)
    { pt := Z
      π :=
        { app := fun e => α.app e.1 e.2
          naturality := fun e e' φ => by
            have h1 := ConcreteCategory.congr_hom (α.naturality φ.1) e.2
            have h2 : α.app e'.1 (X.map φ.1 e.2) = α.app e.1 e.2 ≫ QCoh.map φ.1 := h1
            have h3 : α.app e'.1 (X.map φ.1 e.2) = α.app e'.1 e'.2 := congrArg (α.app e'.1) φ.2
            show 𝟙 Z ≫ α.app e'.1 e'.2 = α.app e.1 e.2 ≫ QCoh.map φ.1
            rw [Category.id_comp, ← h3, h2] } }
  left_inv f := by
    apply limit.hom_ext
    intro e
    rw [limit.lift_π]
    rfl
  right_inv α := by
    apply NatTrans.ext
    funext S
    apply ConcreteCategory.hom_ext
    intro x
    exact limit.lift_π _ _

theorem E_nat (QCoh : Cᵒᵖ ⥤ D) (Z : D) {X Y : Cᵒᵖ ⥤ Type v} (α : X ⟶ Y)
    (f : Z ⟶ qcohPrestack QCoh Y) :
    E QCoh Z X (f ≫ qcohPullback QCoh α) = α ≫ E QCoh Z Y f := by
  apply NatTrans.ext
  funext S
  apply ConcreteCategory.hom_ext
  intro x
  show (f ≫ qcohPullback QCoh α) ≫ limit.π (CategoryOfElements.π X ⋙ QCoh) ⟨S, x⟩ =
    f ≫ limit.π (CategoryOfElements.π Y ⋙ QCoh) ⟨S, α.app S x⟩
  rw [Category.assoc]
  exact congrArg (fun t => f ≫ t) (limit.lift_π _ _)

noncomputable def coc (QCoh : Cᵒᵖ ⥤ D) {I : Type u} [Category.{v} I]
    {F : I ⥤ (Cᵒᵖ ⥤ Type v)} (s : Cone (qcohDiagram QCoh F)) : Cocone F where
  pt := QCoh ⋙ coyoneda.obj (op s.pt)
  ι :=
    { app := fun i => E QCoh s.pt (F.obj i) (s.π.app (op i))
      naturality := fun i j g => by
        have h1 : s.π.app (op j) ≫ qcohPullback QCoh (F.map g) = s.π.app (op i) := s.w g.op
        calc F.map g ≫ E QCoh s.pt (F.obj j) (s.π.app (op j))
            = E QCoh s.pt (F.obj i) (s.π.app (op j) ≫ qcohPullback QCoh (F.map g)) :=
              (E_nat QCoh s.pt (F.map g) (s.π.app (op j))).symm
          _ = E QCoh s.pt (F.obj i) (s.π.app (op i)) := by rw [h1]
          _ = _ := (Category.comp_id _).symm }

noncomputable def lim (QCoh : Cᵒᵖ ⥤ D) {I : Type u} [Category.{v} I]
    {F : I ⥤ (Cᵒᵖ ⥤ Type v)} (c : Cocone F) (hc : IsColimit c) :
    IsLimit (qcohCoconeCone QCoh c) where
  lift s := (E QCoh s.pt c.pt).symm (hc.desc (coc QCoh s))
  fac s j := by
    apply (E QCoh s.pt (F.obj j.unop)).injective
    have h2 : E QCoh s.pt c.pt ((E QCoh s.pt c.pt).symm (hc.desc (coc QCoh s))) =
        hc.desc (coc QCoh s) := Equiv.apply_symm_apply _ _
    exact (E_nat QCoh s.pt (c.ι.app j.unop) _).trans
      ((congrArg (fun t => c.ι.app j.unop ≫ t) h2).trans (hc.fac (coc QCoh s) j.unop))
  uniq s m hm := by
    apply (E QCoh s.pt c.pt).injective
    refine Eq.trans ?_
      (Equiv.apply_symm_apply (E QCoh s.pt c.pt) (hc.desc (coc QCoh s))).symm
    refine hc.uniq (coc QCoh s) _ (fun i => ?_)
    exact (E_nat QCoh s.pt (c.ι.app i) m).symm.trans
      (congrArg (E QCoh s.pt (F.obj i)) (hm (op i)))

end OMA.Aux382250

open OMA.Aux382250

theorem OMA.solution : type_of% @OMA.S_mo_382250.main := by
  intro C _ D _ _ _ QCoh
  refine ⟨fun Z X => ⟨E QCoh Z X, fun f S x => rfl⟩, ?_⟩
  intro I _ F c hc
  exact ⟨⟨lim QCoh c hc⟩,
    ⟨IsLimit.conePointUniqueUpToIso (lim QCoh c hc) (limit.isLimit _),
      fun i => IsLimit.conePointUniqueUpToIso_hom_comp _ _ (op i)⟩⟩
