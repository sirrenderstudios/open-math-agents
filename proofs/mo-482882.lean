-- Upstream: statements/mo-482882.lean (declaration OMA.S_mo_482882.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_482882
import Mathlib

open OMA.S_mo_482882

theorem OMA.solution : type_of% @OMA.S_mo_482882.main := by
  have hperfmap : ∀ (A B : Type) [Group A] [Group B] (f : A →* B),
      Function.Surjective f → commutator A = ⊤ → commutator B = ⊤ := by
    intro A B _ _ f hf hA
    rw [commutator_def, ← Subgroup.map_top_of_surjective f hf, ← Subgroup.map_commutator,
      ← commutator_def, hA]
  have hmapTop : ∀ (G : Type) [Group G],
      (Subgroup.center ↥(⊤ : Subgroup G)).map
        ((Subgroup.topEquiv : (⊤ : Subgroup G) ≃* G) : ↥(⊤ : Subgroup G) →* G) =
        Subgroup.center G := by
    intro G _
    ext x
    constructor
    · intro hx
      obtain ⟨y, hy, rfl⟩ := Subgroup.mem_map.1 hx
      rw [Subgroup.mem_center_iff] at hy ⊢
      intro g
      exact congrArg Subtype.val (hy ⟨g, Subgroup.mem_top g⟩)
    · intro hx
      refine Subgroup.mem_map.2 ⟨⟨x, Subgroup.mem_top x⟩, ?_, rfl⟩
      rw [Subgroup.mem_center_iff] at hx ⊢
      intro g
      exact Subtype.ext (hx g.1)
  have hcT : ∀ (G : Type) [Group G],
      centerSubgroup (⊤ : Subgroup G) = Subgroup.center G := by
    intro G _
    ext x
    constructor
    · intro hx
      obtain ⟨y, hy, rfl⟩ := Subgroup.mem_map.1 hx
      rw [Subgroup.mem_center_iff] at hy ⊢
      intro g
      exact congrArg Subtype.val (hy ⟨g, Subgroup.mem_top g⟩)
    · intro hx
      refine Subgroup.mem_map.2 ⟨⟨x, Subgroup.mem_top x⟩, ?_, rfl⟩
      rw [Subgroup.mem_center_iff] at hx ⊢
      intro g
      exact Subtype.ext (hx g.1)
  have P1 : ∀ (G : Type) [Group G],
      IsNearlySimple (⊤ : Subgroup G) ↔ IsQuasisimple G := by
    intro G _
    have E : (↥(⊤ : Subgroup G) ⧸ Subgroup.center ↥(⊤ : Subgroup G)) ≃*
        (G ⧸ Subgroup.center G) :=
      QuotientGroup.congr _ _ Subgroup.topEquiv (hmapTop G)
    constructor
    · rintro ⟨_, hp, _, hs⟩
      refine ⟨hperfmap _ _ (Subgroup.topEquiv : (⊤ : Subgroup G) ≃* G).toMonoidHom
        (Subgroup.topEquiv : (⊤ : Subgroup G) ≃* G).surjective hp, ?_⟩
      have := hs
      exact E.symm.isSimpleGroup
    · rintro ⟨hp, hs⟩
      refine ⟨inferInstance,
        hperfmap _ _ (Subgroup.topEquiv : (⊤ : Subgroup G) ≃* G).symm.toMonoidHom
          (Subgroup.topEquiv : (⊤ : Subgroup G) ≃* G).symm.surjective hp, ?_, ?_⟩
      · rw [Subgroup.coe_top, Subgroup.centralizer_univ, hcT]
      · have := hs
        exact E.isSimpleGroup
  have L3 : ∀ (G : Type) [Group G] (G₀ Z : Subgroup G) [Z.Normal], G₀.Normal →
      commutator ↥G₀ = ⊤ → Subgroup.centralizer (G₀ : Set G) = Z → Z = centerSubgroup G₀ →
      IsSimpleGroup (↥G₀ ⧸ Subgroup.center ↥G₀) → IsAlmostSimpleGroup (G ⧸ Z) := by
    intro G _ G₀ Z _ hn hp hcz hZ hs
    have hsurj := QuotientGroup.mk'_surjective Z
    obtain ⟨φ, hφ1, hφ⟩ : ∃ φ : ↥G₀ →* ↥(G₀.map (QuotientGroup.mk' Z)),
        (∀ h, ((φ h : ↥(G₀.map (QuotientGroup.mk' Z))) : G ⧸ Z) = QuotientGroup.mk' Z (h : G)) ∧
        Function.Surjective φ :=
      ⟨(QuotientGroup.mk' Z).subgroupMap G₀, fun h => rfl,
        (QuotientGroup.mk' Z).subgroupMap_surjective G₀⟩
    refine ⟨G₀.map (QuotientGroup.mk' Z), hn.map _ hsurj, ?_, ?_, ?_⟩
    · have hker : Subgroup.center ↥G₀ ≤ φ.ker := by
        intro z hz
        rw [MonoidHom.mem_ker]
        have : ((φ z : ↥(G₀.map (QuotientGroup.mk' Z))) : G ⧸ Z) = 1 := by
          rw [hφ1, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, hZ]
          exact Subgroup.mem_map_of_mem _ hz
        exact Subtype.ext this
      have := hs
      haveI : Nontrivial ↥(G₀.map (QuotientGroup.mk' Z)) := by
        obtain ⟨q, hq⟩ := exists_ne (1 : ↥G₀ ⧸ Subgroup.center ↥G₀)
        obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective q
        refine ⟨⟨φ h, 1, fun e => hq ?_⟩⟩
        rw [QuotientGroup.eq_one_iff]
        have e' : QuotientGroup.mk' Z (h : G) = 1 := by rw [← hφ1, e]; rfl
        rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, hZ] at e'
        obtain ⟨z, hz, hzh⟩ := Subgroup.mem_map.1 e'
        have : z = h := Subtype.ext hzh
        rw [← this]; exact hz
      exact IsSimpleGroup.isSimpleGroup_of_surjective
        (QuotientGroup.lift (Subgroup.center ↥G₀) φ hker)
        (QuotientGroup.lift_surjective_of_surjective _ φ hφ hker)
    · exact hperfmap _ _ φ hφ hp
    · rw [eq_bot_iff]
      intro q hq
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      rw [Subgroup.mem_bot, QuotientGroup.eq_one_iff]
      obtain ⟨X, hX⟩ : ∃ X : Subgroup G, X = (Subgroup.centralizer
          ((G₀.map (QuotientGroup.mk' Z) : Subgroup (G ⧸ Z)) : Set (G ⧸ Z))).comap
            (QuotientGroup.mk' Z) := ⟨_, rfl⟩
      have hgX : g ∈ X := by rw [hX]; exact hq
      have hXG : ⁅X, G₀⁆ ≤ Z := by
        rw [Subgroup.commutator_le]
        intro x hx h hh
        rw [hX] at hx
        have hx' : QuotientGroup.mk' Z x ∈ Subgroup.centralizer
            ((G₀.map (QuotientGroup.mk' Z) : Subgroup (G ⧸ Z)) : Set (G ⧸ Z)) := hx
        rw [Subgroup.mem_centralizer_iff] at hx'
        have hc := hx' (QuotientGroup.mk' Z h) (Subgroup.mem_map_of_mem _ hh)
        have : QuotientGroup.mk' Z (x * h * x⁻¹ * h⁻¹) = 1 := by
          rw [map_mul, map_mul, map_mul, map_inv, map_inv, ← hc]
          group
        exact (QuotientGroup.eq_one_iff _).1 this
      have h1 : ⁅⁅X, G₀⁆, G₀⁆ = ⊥ :=
        Subgroup.commutator_eq_bot_iff_le_centralizer.2 (hXG.trans hcz.ge)
      have h2 : ⁅⁅G₀, X⁆, G₀⁆ = ⊥ := by rw [Subgroup.commutator_comm G₀ X]; exact h1
      have h3 : ⁅⁅G₀, G₀⁆, X⁆ = ⊥ := Subgroup.commutator_commutator_eq_bot_of_rotate h2 h1
      have ht : (⊤ : Subgroup ↥G₀).map G₀.subtype = G₀ := by
        rw [← MonoidHom.range_eq_map, Subgroup.range_subtype]
      have hGG : ⁅G₀, G₀⁆ = G₀ := by
        have := congrArg (Subgroup.map G₀.subtype) hp
        rw [commutator_def, Subgroup.map_commutator, ht] at this
        exact this
      rw [hGG, Subgroup.commutator_comm, Subgroup.commutator_eq_bot_iff_le_centralizer, hcz] at h3
      exact h3 hgX
  refine ⟨P1, ?_, ?_, ?_⟩
  · intro G _ G₀ hc
    have hcs : centerSubgroup G₀ = ⊥ := by
      unfold centerSubgroup; rw [hc, Subgroup.map_bot]
    have E2 : (↥G₀ ⧸ Subgroup.center ↥G₀) ≃* ↥G₀ :=
      (QuotientGroup.quotientMulEquivOfEq hc).trans QuotientGroup.quotientBot
    constructor
    · rintro ⟨hn, hp, hcz, hs⟩
      refine ⟨hn, ?_, hp, by rw [hcz, hcs]⟩
      have := hs
      exact E2.symm.isSimpleGroup
    · rintro ⟨hn, hs, hp, hcz⟩
      refine ⟨hn, hp, by rw [hcz, hcs], ?_⟩
      have := hs
      exact E2.isSimpleGroup
  · intro G _ G₀ hns
    obtain ⟨hn, hp, hcz, hs⟩ := hns
    have hN : (centerSubgroup G₀).Normal := by
      rw [← hcz]
      have := hn
      exact Subgroup.normal_centralizer
    refine ⟨hN, by rw [← hcz]; exact Subgroup.center_le_centralizer _, ?_⟩
    intro hN'
    exact L3 G G₀ (centerSubgroup G₀) hn hp hcz rfl hs
  · intro G _ hq
    obtain ⟨hn, hp, hcz, hs⟩ := (P1 G).2 hq
    refine ⟨?_, L3 G ⊤ (Subgroup.center G) hn hp (hcz.trans (hcT G)) (hcT G).symm hs⟩
    intro hcomm
    have hct : Subgroup.center G = ⊤ := by
      ext x
      simp only [Subgroup.mem_center_iff, Subgroup.mem_top, iff_true]
      intro g
      exact hcomm g x
    have := hq.2
    obtain ⟨q, hq'⟩ := exists_ne (1 : G ⧸ Subgroup.center G)
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    apply hq'
    rw [QuotientGroup.eq_one_iff, hct]
    exact Subgroup.mem_top g
