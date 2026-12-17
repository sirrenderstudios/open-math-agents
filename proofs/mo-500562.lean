-- Upstream: statements/mo-500562.lean (declaration OMA.S_mo_500562.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_500562
import Mathlib

open OMA.S_mo_500562
open CategoryTheory Limits

theorem OMA.solution : type_of% @OMA.S_mo_500562.main := by
  intro X k _ _ _ P C _ _ _ _ _ _ A B _ η H _ d base M x _ n hn
  have hsub : ∀ y z : FundamentalGroupoid X, Subsingleton (y ⟶ z) := fun y z =>
    inferInstanceAs (Subsingleton (Path.Homotopic.Quotient y.as z.as))
  have hne : ∀ y z : FundamentalGroupoid X, Nonempty (y ⟶ z) := fun y z =>
    ⟨((simply_connected_iff_unique_homotopic X).mp inferInstance).2 y.as z.as |>.some.default⟩
  let γ : ∀ y z : FundamentalGroupoid X, y ⟶ z := fun y z => Classical.choice (hne y z)
  have hγ : ∀ {y z : FundamentalGroupoid X} (f g : y ⟶ z), f = g := fun f g =>
    (hsub _ _).elim f g
  let b := Module.finBasis k (M.obj x)
  let r := Module.finrank k (M.obj x)
  let U := unitSystem X k
  let π : Fin r → (M ⟶ U) := fun l =>
    { app := fun y => ModuleCat.ofHom ((b.coord l).comp (M.map (γ y x)).hom)
      naturality := by
        intro y z f
        ext v
        simp only [U, unitSystem, Functor.const_obj_map]
        show (b.coord l) ((M.map (γ z x)).hom ((M.map f).hom v)) =
          (b.coord l) ((M.map (γ y x)).hom v)
        rw [← ModuleCat.comp_apply, ← M.map_comp, hγ (f ≫ γ z x) (γ y x)] }
  let ι : Fin r → (U ⟶ M) := fun l =>
    { app := fun y => ModuleCat.ofHom (LinearMap.toSpanSingleton k _ ((M.map (γ x y)).hom (b l)))
      naturality := by
        intro y z f
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro c
        show c • (M.map (γ x z)).hom (b l) = (M.map f).hom (c • (M.map (γ x y)).hom (b l))
        rw [map_smul, ← ModuleCat.comp_apply, ← M.map_comp, hγ (γ x y ≫ f) (γ x z)] }
  have hsum : ∑ l, π l ≫ ι l = 𝟙 M := by
    ext y v
    rw [NatTrans.app_sum, ModuleCat.hom_sum, LinearMap.sum_apply]
    show ∑ l, (b.coord l) ((M.map (γ y x)).hom v) • (M.map (γ x y)).hom (b l) = v
    simp_rw [← map_smul]
    rw [← map_sum]
    simp only [Module.Basis.coord_apply]
    rw [b.sum_repr, ← ModuleCat.comp_apply, ← M.map_comp, hγ (γ y x ≫ γ x y) (𝟙 y),
      M.map_id]
    rfl
  let sqπ : ∀ l, Arrow.mk (η.app M) ⟶ Arrow.mk (η.app U) := fun l =>
    Arrow.homMk (A.map (π l)) (B.map (π l)) (η.naturality (π l))
  let sqι : ∀ l, Arrow.mk (η.app U) ⟶ Arrow.mk (η.app M) := fun l =>
    Arrow.homMk (A.map (ι l)) (B.map (ι l)) (η.naturality (ι l))
  let i : Fin r → (image (η.app M) ⟶ image (η.app U)) := fun l => image.map (sqπ l)
  let j : Fin r → (image (η.app U) ⟶ image (η.app M)) := fun l => image.map (sqι l)
  have hid : ∑ l, i l ≫ j l = 𝟙 _ := by
    rw [← cancel_mono (image.ι (η.app M)), Preadditive.sum_comp, Category.id_comp]
    have : ∀ l, (i l ≫ j l) ≫ image.ι (η.app M) = image.ι (η.app M) ≫ B.map (π l ≫ ι l) := by
      intro l
      have h1 : image.map (sqι l) ≫ image.ι (η.app M) = image.ι (η.app U) ≫ B.map (ι l) :=
        image.map_ι (sqι l)
      have h2 : image.map (sqπ l) ≫ image.ι (η.app U) = image.ι (η.app M) ≫ B.map (π l) :=
        image.map_ι (sqπ l)
      simp only [i, j, Category.assoc]
      rw [h1, ← Category.assoc, h2, Category.assoc, B.map_comp]
    simp_rw [this]
    rw [← Preadditive.comp_sum, ← Functor.map_sum, hsum, B.map_id, Category.comp_id]
  rw [IsZero.iff_id_eq_zero, ← (H n).map_id, ← hid, Functor.map_sum]
  apply Finset.sum_eq_zero
  intro l _
  rw [(H n).map_comp, (base n hn).eq_of_tgt ((H n).map (i l)) 0, zero_comp]
