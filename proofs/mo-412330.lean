-- Upstream: statements/mo-412330.lean (declaration OMA.S_mo_412330.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_412330
import Mathlib

open OMA.S_mo_412330 TopologicalSpace

theorem OMA.solution : type_of% @OMA.S_mo_412330.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro I _ _ M _ ψ hcomp hzero i G hG hvan
    classical
    choose j hj h0 using hvan
    haveI : Nonempty I := ⟨i⟩
    obtain ⟨m, hm⟩ := (insert i (G.image j)).exists_le
    have him : i ≤ m := hm i (Finset.mem_insert_self _ _)
    refine ⟨m, him, hG him (fun g hg => ?_)⟩
    have hjm : j g ≤ m := hm _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem j hg))
    have := hcomp (hj g) hjm g
    rw [h0 g, hzero] at this
    exact this
  · intro X _ _ I _ _ F _ φ hgen hcomp hzero hfg hspread hvan i
    classical
    have hkill : ∀ {a b c : I} (hab : a ≤ b) (hbc : b ≤ c) (x : X),
        (∀ v : F a x, φ hab x v = 0) → ∀ v : F a x, φ (hab.trans hbc) x v = 0 := by
      intro a b c hab hbc x h v
      rw [hcomp hab hbc x v, h v, hzero]
    have hstalk : ∀ (i : I) (x : X), ∃ j, ∃ hij : i ≤ j, ∀ v : F i x, φ hij x v = 0 := by
      intro i x
      obtain ⟨G, hG⟩ := hfg i x
      choose j hj h0 using hvan x i
      haveI : Nonempty I := ⟨i⟩
      obtain ⟨m, hm⟩ := (insert i (G.image j)).exists_le
      have him : i ≤ m := hm i (Finset.mem_insert_self _ _)
      refine ⟨m, him, hG him (fun g hg => ?_)⟩
      have hjm : j g ≤ m := hm _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem j hg))
      have := hcomp (hj g) hjm x g
      rw [h0 g, hzero] at this
      exact this
    have hcombine : ∀ (A B : Set X),
        (∃ j, ∃ hij : i ≤ j, ∀ x ∈ A, ∀ v : F i x, φ hij x v = 0) →
        (∃ j, ∃ hij : i ≤ j, ∀ x ∈ B, ∀ v : F i x, φ hij x v = 0) →
        ∃ j, ∃ hij : i ≤ j, ∀ x ∈ A ∪ B, ∀ v : F i x, φ hij x v = 0 := by
      rintro A B ⟨j₁, h₁, k₁⟩ ⟨j₂, h₂, k₂⟩
      obtain ⟨m, hm1, hm2⟩ := exists_ge_ge j₁ j₂
      refine ⟨m, h₁.trans hm1, ?_⟩
      rintro x (hx | hx) v
      · exact hkill h₁ hm1 x (k₁ x hx) v
      · exact hkill h₂ hm2 x (k₂ x hx) v
    suffices H : ∀ Z : Closeds X, ∃ j, ∃ hij : i ≤ j, ∀ x ∈ (Z : Set X),
        ∀ v : F i x, φ hij x v = 0 by
      obtain ⟨j, hij, h⟩ := H ⊤
      exact ⟨j, hij, fun x v => h x (by simp) v⟩
    intro Z
    refine WellFoundedLT.induction (motive := fun Z : Closeds X => ∃ j, ∃ hij : i ≤ j,
      ∀ x ∈ (Z : Set X), ∀ v : F i x, φ hij x v = 0) Z ?_
    intro Z ih
    by_cases hne : (Z : Set X) = ∅
    · exact ⟨i, le_rfl, fun x hx => ((hne ▸ hx : x ∈ (∅ : Set X))).elim⟩
    · have hZne : (Z : Set X).Nonempty := Set.nonempty_iff_ne_empty.2 hne
      by_cases hirr : IsPreirreducible (Z : Set X)
      · obtain ⟨η, hηZ, hη⟩ := hgen Z Z.isClosed ⟨hZne, hirr⟩
        obtain ⟨j₁, h₁, k₁⟩ := hstalk i η
        obtain ⟨U, hU, hηU, hUk⟩ := hspread h₁ Z η Z.isClosed ⟨hZne, hirr⟩ hηZ hη k₁
        obtain ⟨Z', hZ'⟩ : ∃ Z' : Closeds X, (Z' : Set X) = (Z : Set X) \ U :=
          ⟨⟨(Z : Set X) \ U, Z.isClosed.sdiff hU⟩, rfl⟩
        have hlt : Z' < Z := by
          apply lt_of_le_of_ne
          · apply SetLike.coe_subset_coe.1
            rw [hZ']; exact Set.diff_subset
          · intro heq
            have : η ∈ (Z' : Set X) := by rw [heq]; exact hηZ
            rw [hZ'] at this
            exact this.2 hηU
        obtain ⟨j₂, h₂, k₂⟩ := ih Z' hlt
        rw [hZ'] at k₂
        obtain ⟨j, hij, k⟩ := hcombine ((Z : Set X) ∩ U) ((Z : Set X) \ U)
          ⟨j₁, h₁, hUk⟩ ⟨j₂, h₂, k₂⟩
        refine ⟨j, hij, fun x hx v => k x ?_ v⟩
        by_cases hxU : x ∈ U
        · exact Or.inl ⟨hx, hxU⟩
        · exact Or.inr ⟨hx, hxU⟩
      · rw [isPreirreducible_iff_isClosed_union_isClosed] at hirr
        push_neg at hirr
        obtain ⟨z₁, z₂, hz₁, hz₂, hcov, hn1, hn2⟩ := hirr
        obtain ⟨Z₁, hZ₁⟩ : ∃ Z' : Closeds X, (Z' : Set X) = (Z : Set X) ∩ z₁ :=
          ⟨⟨(Z : Set X) ∩ z₁, Z.isClosed.inter hz₁⟩, rfl⟩
        obtain ⟨Z₂, hZ₂⟩ : ∃ Z' : Closeds X, (Z' : Set X) = (Z : Set X) ∩ z₂ :=
          ⟨⟨(Z : Set X) ∩ z₂, Z.isClosed.inter hz₂⟩, rfl⟩
        have hlt1 : Z₁ < Z := by
          apply lt_of_le_of_ne
          · apply SetLike.coe_subset_coe.1
            rw [hZ₁]; exact Set.inter_subset_left
          · intro heq
            apply hn1
            intro x hx
            have : x ∈ (Z₁ : Set X) := by rw [heq]; exact hx
            rw [hZ₁] at this
            exact this.2
        have hlt2 : Z₂ < Z := by
          apply lt_of_le_of_ne
          · apply SetLike.coe_subset_coe.1
            rw [hZ₂]; exact Set.inter_subset_left
          · intro heq
            apply hn2
            intro x hx
            have : x ∈ (Z₂ : Set X) := by rw [heq]; exact hx
            rw [hZ₂] at this
            exact this.2
        have ih1 := ih Z₁ hlt1
        have ih2 := ih Z₂ hlt2
        simp only [hZ₁] at ih1
        simp only [hZ₂] at ih2
        obtain ⟨j, hij, k⟩ := hcombine _ _ ih1 ih2
        exact ⟨j, hij, fun x hx v =>
          k x ((hcov hx).imp (fun h => ⟨hx, h⟩) (fun h => ⟨hx, h⟩)) v⟩
  · have hcl : ∀ S : Set Bool, @IsClosed Bool ⊤ S → S.Nonempty → S = Set.univ := by
      intro S hS hne
      rcases (TopologicalSpace.isOpen_top_iff _).1 hS.isOpen_compl with h | h
      · exact Set.compl_empty_iff.1 h
      · rw [Set.compl_univ_iff] at h
        rw [h] at hne
        exact absurd hne Set.not_nonempty_empty
    refine ⟨Bool, ⊤, inferInstance, Unit, inferInstance,
      ⟨fun a b => ⟨a, le_rfl, le_of_eq (Subsingleton.elim _ _)⟩⟩,
      fun _ _ => ℕ, fun _ _ => (inferInstance : Zero ℕ), fun _ _ v => v,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro Z hZ hirr
      obtain ⟨η, hη⟩ := hirr.1
      refine ⟨η, hη, ?_⟩
      rw [hcl Z hZ ⟨η, hη⟩]
      letI : TopologicalSpace Bool := ⊤
      exact hcl _ isClosed_closure ⟨η, subset_closure (Set.mem_singleton η)⟩
    · intros; rfl
    · intros; rfl
    · intro i x
      exact ⟨({1} : Finset ℕ), fun hij h v =>
        absurd (h (1 : ℕ) (Finset.mem_singleton_self 1)) Nat.one_ne_zero⟩
    · intro i j hij Z η _ _ _ _ hk
      exact absurd (hk (1 : ℕ)) Nat.one_ne_zero
    · intro x hx
      exfalso
      have h1 := hcl {x} hx ⟨x, rfl⟩
      have h2 : (!x) ∈ ({x} : Set Bool) := by rw [h1]; trivial
      cases x <;> simp at h2
    · exact ⟨true, (), (1 : ℕ), fun j hij => Nat.one_ne_zero⟩
