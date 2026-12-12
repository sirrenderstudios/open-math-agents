-- Upstream: statements/mo-370198.lean (declaration OMA.S_mo_370198.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_370198
import Mathlib

noncomputable section
open TopCat TopologicalSpace CategoryTheory Opposite AlgebraicGeometry
namespace OMA.S_mo_370198

universe w


lemma sb_glue {X : TopCat.{w}} (F : TopCat.Sheaf AddCommGrpCat.{w} X) {U₁ U₂ : TopologicalSpace.Opens X}
    (hcov : (⊤ : TopologicalSpace.Opens X) ≤ U₁ ⊔ U₂) (s₁ : F.1.obj (op U₁)) (s₂ : F.1.obj (op U₂))
    (h : ∀ (W : TopologicalSpace.Opens X) (f₁ : W ⟶ U₁) (f₂ : W ⟶ U₂),
      F.1.map f₁.op s₁ = F.1.map f₂.op s₂) :
    ∃ s : F.1.obj (op ⊤), F.1.map (homOfLE le_top : U₁ ⟶ ⊤).op s = s₁ := by
  obtain ⟨s, hs, -⟩ := F.existsUnique_gluing' (fun b : Bool => cond b U₁ U₂) ⊤
    (fun b => homOfLE le_top) (by rw [iSup_bool_eq]; exact hcov)
    (fun b => Bool.rec (motive := fun b => F.1.obj (op (cond b U₁ U₂))) s₂ s₁ b)
    (by intro i k; cases i <;> cases k <;> first | rfl | exact h _ _ _ | exact (h _ _ _).symm)
  exact ⟨s, hs true⟩

lemma sb_nat {Y : Scheme} {M N : Y.Modules} (φ : M ⟶ N) {U V : Y.Opens} (i : V ⟶ U)
    (x : Γ(M, U)) :
    N.presheaf.map i.op ((φ.app U).hom x) = (φ.app V).hom (M.presheaf.map i.op x) :=
  (ConcreteCategory.congr_hom (φ.mapPresheaf.naturality i.op) x).symm

theorem sb_main : type_of% @main := by
  intro Y E F G a d y hc U hu hy s hs ha frame hd hq T j hj ht hoff hinj
  classical
  let TS : TopCat.Sheaf Ab Y := ⟨T.presheaf, T.isSheaf⟩
  let GS : TopCat.Sheaf Ab Y := ⟨G.presheaf, G.isSheaf⟩
  let V : Y.Opens := ⟨{y}ᶜ, hc.isOpen_compl⟩
  have hyV : y ∉ V := fun h => h rfl
  have hcovW : ∀ W : Y.Opens, y ∈ W → (⊤ : Y.Opens) ≤ W ⊔ V := by
    intro W hW p _
    by_cases hp : p = y
    · subst hp; exact Or.inl hW
    · exact Or.inr hp
  have hvan : ∀ (W : Y.Opens), y ∉ W → ∀ t : Γ(T, W), t = 0 := by
    intro W hW t
    apply TopCat.Presheaf.section_ext TS W t 0
    intro p hp
    have hpy : p ≠ y := fun h => hW (h ▸ hp)
    have := hoff p hpy
    exact Subsingleton.elim _ _
  have hext : ∀ (W : Y.Opens), y ∈ W → ∀ t : Γ(T, W),
      ∃ τ : Γ(T, ⊤), T.presheaf.map (homOfLE le_top : W ⟶ ⊤).op τ = t := by
    intro W hW t
    refine sb_glue TS (hcovW W hW) t 0 (fun W' f₁ f₂ => ?_)
    rw [map_zero]
    exact hvan W' (fun h => hyV (f₂.le h)) _
  obtain ⟨g0, hg0⟩ := exists_ne (0 : T.presheaf.stalk y)
  obtain ⟨W, hyW, t, htg⟩ := TopCat.Presheaf.exists_germ_eq T.presheaf g0
  obtain ⟨τ, hτ⟩ := hext W hyW t
  let τU := T.presheaf.map (homOfLE le_top : U ⟶ ⊤).op τ
  have hτU : τU ≠ 0 := by
    intro h0
    apply hg0
    rw [← htg, ← hτ, TopCat.Presheaf.germ_res_apply]
    have := congrArg (T.presheaf.germ U y hy) h0
    rw [map_zero] at this
    rw [← this]
    exact (TopCat.Presheaf.germ_res_apply T.presheaf _ y hy τ).symm
  have hx0 : (a.app U).hom ((j.app U).hom τU) ≠ 0 := by
    intro h; apply hτU; apply hj; apply ha; simpa using h
  obtain ⟨e, he⟩ := hq s
  have hres : F.presheaf.map (homOfLE (Y.basicOpen_le s)).op
      ((a.app U).hom ((j.app U).hom τU)) = 0 := by
    rw [sb_nat, sb_nat, hvan _ hs (T.presheaf.map _ τU), map_zero, map_zero]
  have hloc := he ((a.app U).hom ((j.app U).hom τU))
  rw [hres, map_zero, LocalizedModule.mkLinearMap_apply, ← LocalizedModule.zero_mk 1,
    LocalizedModule.mk_eq] at hloc
  obtain ⟨⟨_, n, rfl⟩, hn⟩ := hloc
  have hex : ∃ n : ℕ, s ^ n • (a.app U).hom ((j.app U).hom τU) = 0 :=
    ⟨n, by simpa [Submonoid.smul_def] using hn.symm⟩
  have hm0 : Nat.find hex ≠ 0 := fun h => hx0 (by simpa [h] using Nat.find_spec hex)
  have hz : ¬ s ^ (Nat.find hex - 1) • (a.app U).hom ((j.app U).hom τU) = 0 :=
    Nat.find_min hex (by omega)
  have hsz : s • (s ^ (Nat.find hex - 1) • (a.app U).hom ((j.app U).hom τU)) = 0 := by
    rw [smul_smul, ← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hm0)]
    exact Nat.find_spec hex
  obtain ⟨τ', hτ'⟩ := hext U hy (s ^ (Nat.find hex - 1) • τU)
  have he'U : F.presheaf.map (homOfLE le_top : U ⟶ ⊤).op ((a.app ⊤).hom ((j.app ⊤).hom τ')) =
      s ^ (Nat.find hex - 1) • (a.app U).hom ((j.app U).hom τU) := by
    rw [sb_nat, sb_nat, hτ']; simp
  have hde : (d.app ⊤).hom ((a.app ⊤).hom ((j.app ⊤).hom τ')) = 0 := by
    refine TopCat.Sheaf.eq_of_locally_eq₂ GS (homOfLE le_top : U ⟶ ⊤) (homOfLE le_top : V ⟶ ⊤)
      (hcovW U hy) _ _ ?_ ?_
    · change G.presheaf.map _ _ = G.presheaf.map _ _
      rw [map_zero, sb_nat, he'U]
      apply frame.injective
      rw [hd, hsz, map_zero]
    · change G.presheaf.map _ _ = G.presheaf.map _ _
      rw [map_zero, sb_nat, sb_nat, sb_nat, hvan V hyV (T.presheaf.map _ τ'), map_zero, map_zero,
        map_zero]
  apply hz
  rw [← he'U, hinj (hde.trans (map_zero _).symm), map_zero]

end OMA.S_mo_370198

theorem OMA.solution : type_of% @OMA.S_mo_370198.main := OMA.S_mo_370198.sb_main
