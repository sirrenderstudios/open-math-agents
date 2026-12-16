import OMAStatements.S_mo_248145
import Mathlib

-- Problem: Elementary classes of groups
-- Upstream: formal-conjectures statements/mo-248145.lean:0 (declaration OMA.S_mo_248145.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.P248145
open OMA.S_mo_248145
open scoped commutatorElement

section Closure
variable {B : ∀ (G : Type) [Group G], Prop}

lemma ec_base {G : Type} [Group G] (h : B G) : ElemClosure B G :=
  fun _ h1 _ _ _ _ _ => h1 G h

lemma ec_iso {H K : Type} [Group H] [Group K] (e : H ≃* K) (h : ElemClosure B H) :
    ElemClosure B K :=
  fun C h1 h2 h3 h4 h5 h6 => h2 H K e (h C h1 h2 h3 h4 h5 h6)

lemma ec_sub {H : Type} [Group H] (K : Subgroup H) (h : ElemClosure B H) : ElemClosure B K :=
  fun C h1 h2 h3 h4 h5 h6 => h3 H K (h C h1 h2 h3 h4 h5 h6)

lemma ec_quot {H : Type} [Group H] (N : Subgroup H) [N.Normal] (h : ElemClosure B H) :
    ElemClosure B (H ⧸ N) :=
  fun C h1 h2 h3 h4 h5 h6 => h4 H N (h C h1 h2 h3 h4 h5 h6)

lemma ec_ext {H : Type} [Group H] (N : Subgroup H) [N.Normal] (hN : ElemClosure B N)
    (hQ : ElemClosure B (H ⧸ N)) : ElemClosure B H :=
  fun C h1 h2 h3 h4 h5 h6 => h5 H N (hN C h1 h2 h3 h4 h5 h6) (hQ C h1 h2 h3 h4 h5 h6)

lemma ec_union {H : Type} [Group H] (ι : Type) [Nonempty ι] (F : ι → Subgroup H)
    (hd : Directed (· ≤ ·) F) (ht : (⨆ i, F i) = ⊤) (hF : ∀ i, ElemClosure B (F i)) :
    ElemClosure B H :=
  fun C h1 h2 h3 h4 h5 h6 => h6 H ι F hd ht (fun i => hF i C h1 h2 h3 h4 h5 h6)

lemma ec_mono {B₂ : ∀ (G : Type) [Group G], Prop} (hm : ∀ (G : Type) [Group G], B G → B₂ G)
    {G : Type} [Group G] (h : ElemClosure B G) : ElemClosure B₂ G :=
  fun C h1 h2 h3 h4 h5 h6 => h C (fun H _ hb => h1 H (hm H hb)) h2 h3 h4 h5 h6

lemma ec_idem {G : Type} [Group G] (h : ElemClosure (ElemClosure B) G) : ElemClosure B G :=
  h (ElemClosure B) (fun _ _ hb => hb) (fun _ _ _ _ e hc => ec_iso e hc)
    (fun _ _ K hc => ec_sub K hc) (fun _ _ N _ hc => ec_quot N hc)
    (fun _ _ N _ a b => ec_ext N a b) (fun _ _ ι _ F hd ht hF => ec_union ι F hd ht hF)

end Closure

lemma sq_baseFA : IsSQClosed BaseFA := by
  refine ⟨?_, ?_, ?_⟩
  · intro G H _ _ e h
    rcases h with hf | hc
    · exact Or.inl (Finite.of_equiv G e.toEquiv)
    · refine Or.inr (fun a b => e.symm.injective ?_)
      rw [map_mul, map_mul, hc]
  · intro G _ K h
    rcases h with hf | hc
    · exact Or.inl inferInstance
    · exact Or.inr (fun a b => Subtype.ext (hc a b))
  · intro G _ N _ h
    rcases h with hf | hc
    · exact Or.inl inferInstance
    · refine Or.inr (fun a b => ?_)
      induction a using QuotientGroup.induction_on
      induction b using QuotientGroup.induction_on
      rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, hc]

lemma sq_nil : IsSQClosed (fun G _ => Group.IsNilpotent G) := by
  refine ⟨?_, ?_, ?_⟩
  · intro G H _ _ e h
    exact Group.nilpotent_of_mulEquiv e
  · intro G _ K h
    infer_instance
  · intro G _ N _ h
    infer_instance

lemma sq_solv : IsSQClosed (fun G _ => Group.IsSolvable G) := by
  refine ⟨?_, ?_, ?_⟩
  · intro G H _ _ e h
    exact Group.isSolvable_of_surjective (f := e.toMonoidHom) e.surjective
  · intro G _ K h
    infer_instance
  · intro G _ N _ h
    infer_instance

lemma lf_aux {G H : Type} [Group G] [Group H] (f : G →* H) (t : Finset G) (s : Finset H)
    (hs : (s : Set H) ⊆ f '' t) (ht : Finite (Subgroup.closure (t : Set G))) :
    Finite (Subgroup.closure (s : Set H)) := by
  have h1 : Subgroup.closure (s : Set H) ≤ (Subgroup.closure (t : Set G)).map f := by
    rw [Subgroup.closure_le]
    exact hs.trans (Set.image_mono Subgroup.subset_closure)
  have h2 : ((Subgroup.closure (t : Set G)).map f : Set H).Finite := by
    rw [Subgroup.coe_map]
    exact (@Set.toFinite _ _ ht).image f
  exact (h2.subset (fun x hx => h1 hx)).to_subtype

lemma sq_lf : IsSQClosed IsLocallyFinite := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro G H _ _ e h s
    refine lf_aux e.toMonoidHom (s.image e.symm) s ?_ (h _)
    intro x hx
    exact ⟨e.symm x, Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_coe.1 hx)), by simp⟩
  · intro G _ K h s
    have ht := h (s.image K.subtype)
    have h1 : Subgroup.closure (s : Set K) ≤
        (Subgroup.closure ((s.image K.subtype : Finset G) : Set G)).comap K.subtype := by
      rw [Subgroup.closure_le]
      intro x hx
      exact Subgroup.subset_closure (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hx))
    refine Finite.of_injective (fun x : Subgroup.closure (s : Set K) =>
      (⟨K.subtype x.1, h1 x.2⟩ : Subgroup.closure ((s.image K.subtype : Finset G) : Set G))) ?_
    intro a b hab
    apply Subtype.ext
    apply Subtype.ext
    simpa using congrArg Subtype.val hab
  · intro G _ N _ h s
    let σ := Function.surjInv (QuotientGroup.mk_surjective (s := N))
    refine lf_aux (QuotientGroup.mk' N) (s.image σ) s ?_ (h _)
    intro x hx
    exact ⟨σ x, Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_coe.1 hx)), by simp [σ, Function.surjInv_eq]⟩

lemma not_finite_mulInt : ¬ Finite (Multiplicative ℤ) := by
  intro h
  have := Finite.of_equiv _ (Multiplicative.toAdd : Multiplicative ℤ ≃ ℤ)
  exact not_finite ℤ

lemma S3_solv : Group.IsSolvable (Equiv.Perm (Fin 3)) := by
  have hA : Group.IsSolvable (alternatingGroup (Fin 3)) :=
    Group.isSolvable_of_comm (by decide)
  exact Group.isSolvable_of_ker_le_range (alternatingGroup (Fin 3)).subtype Equiv.Perm.sign
    (by rw [Subgroup.range_subtype]; exact le_refl _)

lemma S3_center : ∀ z : Equiv.Perm (Fin 3), (∀ g : Equiv.Perm (Fin 3), g * z = z * g) → z = 1 := by
  decide

lemma S3_not_nil : ¬ Group.IsNilpotent (Equiv.Perm (Fin 3)) := by
  intro h
  apply Group.IsNilpotent.center_ne_bot (G := Equiv.Perm (Fin 3))
  rw [Subgroup.eq_bot_iff_forall]
  intro z hz
  exact S3_center z (Subgroup.mem_center_iff.1 hz)

lemma D4_nil : Group.IsNilpotent (DihedralGroup 4) :=
  IsPGroup.isNilpotent (p := 2) (IsPGroup.of_card (n := 3) (by rw [DihedralGroup.nat_card]; norm_num))

lemma pow_two_units (x : ℕ → ℤˣ) : x ^ 2 = 1 := by
  funext n
  simp [Int.units_sq]

lemma lf_pi : IsLocallyFinite ((ℕ → ℤˣ) × Equiv.Perm (Fin 3)) := by
  classical
  intro s
  let K1 : Subgroup (ℕ → ℤˣ) :=
    Subgroup.closure ((s.image (MonoidHom.fst (ℕ → ℤˣ) (Equiv.Perm (Fin 3))) : Finset _) : Set _)
  have hK1 : Finite K1 := by
    apply CommGroup.finite_of_fg_isMulTorsion
    intro g
    rw [isOfFinOrder_iff_pow_eq_one]
    exact ⟨2, by norm_num, Subtype.ext (pow_two_units g.1)⟩
  have h1 : Subgroup.closure (s : Set ((ℕ → ℤˣ) × Equiv.Perm (Fin 3))) ≤
      K1.comap (MonoidHom.fst (ℕ → ℤˣ) (Equiv.Perm (Fin 3))) := by
    rw [Subgroup.closure_le]
    intro x hx
    exact Subgroup.subset_closure (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hx))
  refine Finite.of_injective (fun x : Subgroup.closure (s : Set ((ℕ → ℤˣ) × Equiv.Perm (Fin 3))) =>
    ((⟨x.1.1, h1 x.2⟩ : K1), x.1.2)) ?_
  intro a b hab
  simp only [Prod.mk.injEq, Subtype.mk.injEq] at hab
  exact Subtype.ext (Prod.ext (congrArg Subtype.val hab.1) hab.2)

lemma ec_derived : ∀ (n : ℕ) (G : Type) [Group G],
    ElemClosure BaseFA (derivedSeries G n) → ElemClosure BaseFA G := by
  intro n
  induction n with
  | zero =>
    intro G _ h
    exact ec_iso ((MulEquiv.subgroupCongr (derivedSeries_zero G)).trans Subgroup.topEquiv) h
  | succ n ih =>
    intro G _ h
    apply ih G
    have hN := derivedSeries_normal G (n + 1)
    have hle : derivedSeries G (n + 1) ≤ derivedSeries G n :=
      derivedSeries_antitone G (Nat.le_succ n)
    refine ec_ext ((derivedSeries G (n + 1)).subgroupOf (derivedSeries G n)) ?_ ?_
    · exact ec_iso (Subgroup.subgroupOfEquivOfLe hle).symm h
    · refine ec_base (Or.inr ?_)
      intro a b
      induction a using QuotientGroup.induction_on with | H a => ?_
      induction b using QuotientGroup.induction_on with | H b => ?_
      rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq,
        Subgroup.mem_subgroupOf, derivedSeries_succ]
      have he : (((a * b)⁻¹ * (b * a) : derivedSeries G n) : G) =
          (⁅(b : G)⁻¹, (a : G)⁻¹⁆ : G) := by
        simp [commutatorElement_def, mul_assoc]
      rw [he]
      exact Subgroup.commutator_mem_commutator (inv_mem b.2) (inv_mem a.2)

lemma ec_solv (G : Type) [Group G] (h : Group.IsSolvable G) : ElemClosure BaseFA G := by
  obtain ⟨n, hn⟩ := h.solvable
  apply ec_derived n G
  refine ec_base (Or.inr ?_)
  have h1 : ∀ x : derivedSeries G n, x = 1 := by
    intro x
    have hx : (x : G) ∈ (⊥ : Subgroup G) := by
      rw [← hn]
      exact x.2
    rw [Subgroup.mem_bot] at hx
    exact Subtype.ext hx
  intro a b
  rw [h1 a, h1 b]

lemma ec_lf (G : Type) [Group G] (h : IsLocallyFinite G) : ElemClosure BaseFA G := by
  classical
  refine ec_union (Finset G) (fun s => Subgroup.closure (s : Set G)) ?_ ?_ ?_
  · intro s t
    refine ⟨s ∪ t, Subgroup.closure_mono ?_, Subgroup.closure_mono ?_⟩
    · intro x hx
      simp [hx]
    · intro x hx
      simp [hx]
  · rw [eq_top_iff]
    intro g _
    exact Subgroup.mem_iSup_of_mem {g} (Subgroup.subset_closure (by simp))
  · intro s
    exact ec_base (Or.inl (h s))

theorem solution_body :
    (∀ (B : ∀ (G : Type) [Group G], Prop),
      (∀ (G : Type) [Group G], B G → ElemClosure B G) ∧
      (∀ (G : Type) [Group G], ElemClosure (ElemClosure B) G ↔ ElemClosure B G) ∧
      IsSQClosed (ElemClosure B)) ∧
    (∀ (B₁ B₂ : ∀ (G : Type) [Group G], Prop),
      (∀ (G : Type) [Group G], B₁ G → B₂ G) →
      ∀ (G : Type) [Group G], ElemClosure B₁ G → ElemClosure B₂ G) ∧
    (IsSQClosed BaseFA ∧
      IsSQClosed (fun G _ => Group.IsNilpotent G) ∧
      IsSQClosed (fun G _ => Group.IsSolvable G) ∧
      IsSQClosed IsLocallyFinite) ∧
    ((Group.IsNilpotent (Multiplicative ℤ × DihedralGroup 4) ∧
        ¬ BaseFA (Multiplicative ℤ × DihedralGroup 4)) ∧
      (Group.IsSolvable (Multiplicative ℤ × Equiv.Perm (Fin 3)) ∧
        ¬ Group.IsNilpotent (Multiplicative ℤ × Equiv.Perm (Fin 3)) ∧
        ¬ BaseFA (Multiplicative ℤ × Equiv.Perm (Fin 3))) ∧
      (IsLocallyFinite ((ℕ → ℤˣ) × Equiv.Perm (Fin 3)) ∧
        ¬ BaseFA ((ℕ → ℤˣ) × Equiv.Perm (Fin 3))) ∧
      (IsLocallyFinite (Equiv.Perm (Fin 5)) ∧
        ¬ Group.IsSolvable (Equiv.Perm (Fin 5)))) ∧
    (∀ (G : Type) [Group G],
      (Group.IsSolvable G → ElemClosure BaseFA G) ∧
      (IsLocallyFinite G → ElemClosure BaseFA G)) ∧
    (∀ (G : Type) [Group G],
      (ElemClosure (fun H _ => BaseFA H ∨ Group.IsNilpotent H) G ↔ ElemClosure BaseFA G) ∧
      (ElemClosure (fun H _ => BaseFA H ∨ Group.IsSolvable H) G ↔ ElemClosure BaseFA G) ∧
      (ElemClosure (fun H _ => BaseFA H ∨ IsLocallyFinite H) G ↔ ElemClosure BaseFA G)) := by
  refine ⟨?_, ?_, ⟨sq_baseFA, sq_nil, sq_solv, sq_lf⟩, ?_, ?_, ?_⟩
  · intro B
    refine ⟨fun G _ h => ec_base h, fun G _ => ⟨ec_idem, ec_mono (fun H _ h => ec_base h)⟩, ?_⟩
    exact ⟨fun e h => ec_iso e h, fun K h => ec_sub K h, fun N _ h => ec_quot N h⟩
  · intro B₁ B₂ hm G _ h
    exact ec_mono hm h
  · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨lf_pi, ?_⟩, ⟨?_, Equiv.Perm.not_isSolvable_fin_5⟩⟩
    · have := D4_nil
      infer_instance
    · rintro (hf | hc)
      · exact not_finite_mulInt (Finite.of_surjective (Prod.fst : Multiplicative ℤ × DihedralGroup 4 → Multiplicative ℤ) Prod.fst_surjective)
      · have h := congrArg Prod.snd (hc (1, DihedralGroup.r 1) (1, DihedralGroup.sr 0))
        revert h
        decide
    · have := S3_solv
      infer_instance
    · intro h
      exact S3_not_nil (Group.nilpotent_of_surjective
        (MonoidHom.snd (Multiplicative ℤ) (Equiv.Perm (Fin 3))) (fun y => ⟨(1, y), rfl⟩))
    · rintro (hf | hc)
      · exact not_finite_mulInt (Finite.of_surjective (Prod.fst : Multiplicative ℤ × Equiv.Perm (Fin 3) → Multiplicative ℤ) Prod.fst_surjective)
      · have h := congrArg Prod.snd (hc (1, Equiv.swap 0 1) (1, Equiv.swap 1 2))
        revert h
        decide
    · rintro (hf | hc)
      · have : Finite (ℕ → ℤˣ) :=
          Finite.of_surjective (Prod.fst : _ × Equiv.Perm (Fin 3) → (ℕ → ℤˣ)) Prod.fst_surjective
        have : Nontrivial ℤˣ := ⟨⟨1, -1, by decide⟩⟩
        exact not_finite (ℕ → ℤˣ)
      · have h := congrArg Prod.snd (hc (1, Equiv.swap 0 1) (1, Equiv.swap 1 2))
        revert h
        decide
    · intro s
      infer_instance
  · intro G _
    exact ⟨ec_solv G, ec_lf G⟩
  · intro G _
    refine ⟨⟨fun h => ec_idem (ec_mono ?_ h), ec_mono (fun H _ h => Or.inl h)⟩,
      ⟨fun h => ec_idem (ec_mono ?_ h), ec_mono (fun H _ h => Or.inl h)⟩,
      ⟨fun h => ec_idem (ec_mono ?_ h), ec_mono (fun H _ h => Or.inl h)⟩⟩
    · intro H _ h
      rcases h with h | h
      · exact ec_base h
      · exact ec_solv H inferInstance
    · intro H _ h
      rcases h with h | h
      · exact ec_base h
      · exact ec_solv H h
    · intro H _ h
      rcases h with h | h
      · exact ec_base h
      · exact ec_lf H h

end OMA.P248145

theorem OMA.solution : type_of% @OMA.S_mo_248145.main := OMA.P248145.solution_body
