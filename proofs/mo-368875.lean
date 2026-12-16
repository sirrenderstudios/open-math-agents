import OMAStatements.S_mo_368875
import Mathlib

-- Problem: Algebraic spaces as quotients of schemes (Definition from wikipedia)
-- Upstream: formal-conjectures statements/mo-368875.lean:0 (declaration OMA.S_mo_368875.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.P368875
open OMA.S_mo_368875
universe u

theorem part1 : (∀ {S ι : Type*} [TopologicalSpace S] (U : ι → Set S),
      (∀ i, IsOpen (U i)) → (⋃ i, U i) = Set.univ →
      (∀ a, (a, a) ∈ coverRel U) ∧
      (∀ a b, (a, b) ∈ coverRel U → (b, a) ∈ coverRel U) ∧
      (∀ a b c, (a, b) ∈ coverRel U → (b, c) ∈ coverRel U → (a, c) ∈ coverRel U) ∧
      IsOpenMap (fun p : coverRel U => p.1.1) ∧
      IsOpenMap (fun p : coverRel U => p.1.2) ∧
      (∃ f : Quot (fun a b => (a, b) ∈ coverRel U) → S, Function.Bijective f) ∧
      (IsClosed (coverRel U) ↔ IsClosed (Set.diagonal S))) := by
  intro S ι _ U hU hcov
  let π : (Σ i, U i) → S := fun a => a.2.1
  have hπc : Continuous π := continuous_sigma (fun i => continuous_subtype_val)
  have hπo : IsOpenMap π := isOpenMap_sigma.2 (fun i => (hU i).isOpenMap_subtype_val)
  have hπs : Function.Surjective π := by
    intro x
    have hx : x ∈ ⋃ i, U i := hcov ▸ Set.mem_univ x
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hx
    exact ⟨⟨i, x, hi⟩, rfl⟩
  have hR : coverRel U = Prod.map π π ⁻¹' Set.diagonal S := by
    ext p; rfl
  refine ⟨fun a => rfl, fun a b h => h.symm, fun a b c h1 h2 => h1.trans h2, ?_, ?_, ?_, ?_⟩
  · intro O hO
    obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.1 hO
    rw [isOpen_iff_forall_mem_open]
    rintro a ⟨⟨⟨a', b⟩, hab⟩, hmem, rfl⟩
    obtain ⟨V1, V2, hV1, hV2, ha, hb, hsub⟩ := isOpen_prod_iff.1 hW a' b hmem
    refine ⟨V1 ∩ π ⁻¹' (π '' V2), ?_, (hV1.inter ((hπo _ hV2).preimage hπc)), ha, b, hb, hab.symm⟩
    rintro c ⟨hc1, d, hd, hcd⟩
    exact ⟨⟨(c, d), hcd.symm⟩, hsub (Set.mk_mem_prod hc1 hd), rfl⟩
  · intro O hO
    obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.1 hO
    rw [isOpen_iff_forall_mem_open]
    rintro b ⟨⟨⟨a, b'⟩, hab⟩, hmem, rfl⟩
    obtain ⟨V1, V2, hV1, hV2, ha, hb, hsub⟩ := isOpen_prod_iff.1 hW a b' hmem
    refine ⟨V2 ∩ π ⁻¹' (π '' V1), ?_, (hV2.inter ((hπo _ hV1).preimage hπc)), hb, a, ha, hab⟩
    rintro c ⟨hc2, d, hd, hcd⟩
    exact ⟨⟨(d, c), hcd⟩, hsub (Set.mk_mem_prod hd hc2), rfl⟩
  · refine ⟨Quot.lift π (fun a b h => h), ?_, ?_⟩
    · intro x y
      induction x using Quot.ind
      induction y using Quot.ind
      intro h
      exact Quot.sound h
    · intro x
      obtain ⟨a, rfl⟩ := hπs x
      exact ⟨Quot.mk _ a, rfl⟩
  · rw [hR]
    constructor
    · intro h
      have hs : Function.Surjective (Prod.map π π) := hπs.prodMap hπs
      have ho : IsOpenMap (Prod.map π π) := hπo.prodMap hπo
      rw [← isOpen_compl_iff] at h ⊢
      have := ho _ h
      rwa [← Set.preimage_compl, Set.image_preimage_eq _ hs] at this
    · intro h
      exact h.preimage (hπc.prodMap hπc)

lemma p2_inj (K : Type*) [CommRing K] :
    Function.Injective (AddMonoidAlgebra.mapDomainRingHom K (Nat.castAddMonoidHom ℤ)) :=
  fun a b hab =>
    AddMonoidAlgebra.mapDomain_injective (R := K) (f := ((↑) : ℕ → ℤ)) Nat.cast_injective hab

lemma p2_fac (K : Type*) [CommRing K] (P : MvPolynomial (Fin 2) K) :
    doubledOriginMap K P = AddMonoidAlgebra.mapDomainRingHom K (Nat.castAddMonoidHom ℤ)
      (MvPolynomial.aeval (fun _ => AddMonoidAlgebra.single (1 : ℕ) (1 : K)) P) := by
  have e : doubledOriginMap K = (AddMonoidAlgebra.mapDomainRingHom K (Nat.castAddMonoidHom ℤ)).comp
      (MvPolynomial.aeval (R := K) (fun (_ : Fin 2) => AddMonoidAlgebra.single (1 : ℕ) (1 : K))).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [doubledOriginMap, AddMonoidAlgebra.mapDomainRingHom]
    · intro i
      simp [doubledOriginMap, AddMonoidAlgebra.mapDomainRingHom]
  rw [e]
  rfl

lemma p2_coeff (K : Type*) [CommRing K] (x : AddMonoidAlgebra K ℕ) :
    (AddMonoidAlgebra.mapDomainRingHom K (Nat.castAddMonoidHom ℤ) x).coeff (-1) = 0 := by
  change (Finsupp.mapDomain _ x.coeff) (-1) = 0
  refine Finsupp.mapDomain_of_notMem_range _ _ ?_
  rintro ⟨n, hn⟩
  simp at hn

lemma p2_theta (K : Type*) [CommRing K] :
    let I : Ideal (MvPolynomial (Fin 2) K) := Ideal.span {MvPolynomial.X 1 - MvPolynomial.X 0}
    (AddMonoidAlgebra.lift K (MvPolynomial (Fin 2) K ⧸ I) ℕ
        (powersHom _ (Ideal.Quotient.mk I (MvPolynomial.X 0)))).comp
      (MvPolynomial.aeval (fun _ => AddMonoidAlgebra.single (1 : ℕ) (1 : K)))
      = Ideal.Quotient.mkₐ K I := by
  intro I
  have hmem : MvPolynomial.X 1 - MvPolynomial.X 0 ∈ I :=
    Ideal.subset_span (Set.mem_singleton _)
  have h10 : Ideal.Quotient.mk I (MvPolynomial.X 1) = Ideal.Quotient.mk I (MvPolynomial.X 0) :=
    Ideal.Quotient.eq.2 hmem
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i
  · simp
  · simp
    exact h10.symm

theorem part2 : (∀ (K : Type*) [CommRing K] [Nontrivial K],
      ¬ Function.Surjective (doubledOriginMap K) ∧
      (∀ P : MvPolynomial (Fin 2) K,
        doubledOriginMap K P = 0 ↔
        ∃ Q : MvPolynomial (Fin 2) K, P = (MvPolynomial.X 1 - MvPolynomial.X 0) * Q)) := by
  intro K _ _
  refine ⟨?_, ?_⟩
  · intro hs
    obtain ⟨P, hP⟩ := hs (AddMonoidAlgebra.single (-1 : ℤ) (1 : K))
    have h1 := p2_coeff K (MvPolynomial.aeval (fun _ => AddMonoidAlgebra.single (1 : ℕ) (1 : K)) P)
    rw [← p2_fac, hP] at h1
    simp at h1
  · intro P
    constructor
    · intro hP
      have hgP : MvPolynomial.aeval (fun _ => AddMonoidAlgebra.single (1 : ℕ) (1 : K)) P = 0 := by
        apply p2_inj K
        rw [map_zero, ← p2_fac, hP]
      have h5 := congrArg (fun f => f P) (p2_theta K)
      simp only [AlgHom.comp_apply, hgP, map_zero, Ideal.Quotient.mkₐ_eq_mk] at h5
      have hmk := h5.symm
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton'] at hmk
      obtain ⟨Q, hQ⟩ := hmk
      exact ⟨Q, by rw [← hQ, mul_comm]⟩
    · rintro ⟨Q, rfl⟩
      simp [doubledOriginMap]

noncomputable def phi368 : (Fin 2 →₀ ℕ) →+ ℤ × ℕ :=
  AddMonoidHom.prod ((Nat.castAddMonoidHom ℤ).comp (Finsupp.applyAddHom 0)) (Finsupp.applyAddHom 1)

lemma p3_phi_inj : Function.Injective phi368 := by
  intro m n hmn
  simp only [phi368, AddMonoidHom.prod_apply, AddMonoidHom.coe_comp, Function.comp_apply,
    Finsupp.applyAddHom_apply, Nat.coe_castAddMonoidHom, Prod.mk.injEq, Nat.cast_inj] at hmn
  ext i
  fin_cases i
  · exact hmn.1
  · exact hmn.2

lemma p3_J_inj (K : Type*) [CommRing K] :
    Function.Injective (AddMonoidAlgebra.mapDomainRingHom K phi368) := fun a b hab =>
  AddMonoidAlgebra.mapDomain_injective (R := K) p3_phi_inj hab

lemma p3_JC (K : Type*) [CommRing K] (a : K) :
    AddMonoidAlgebra.mapDomain (⇑phi368) (MvPolynomial.C a : MvPolynomial (Fin 2) K) =
      AddMonoidAlgebra.single 0 a := by
  have h : (MvPolynomial.C a : MvPolynomial (Fin 2) K) = AddMonoidAlgebra.single 0 a := by
    rw [MvPolynomial.C_apply, MvPolynomial.single_eq_monomial]
  rw [h, AddMonoidAlgebra.mapDomain_single, map_zero]

lemma p3_JX0 (K : Type*) [CommRing K] :
    AddMonoidAlgebra.mapDomain (⇑phi368) (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) =
      AddMonoidAlgebra.single ((1 : ℤ), (0 : ℕ)) (1 : K) := by
  have h : (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) =
      AddMonoidAlgebra.single (Finsupp.single 0 1) 1 := by
    rw [MvPolynomial.X, MvPolynomial.single_eq_monomial]
  rw [h, AddMonoidAlgebra.mapDomain_single]
  simp [phi368]

lemma p3_JX1 (K : Type*) [CommRing K] :
    AddMonoidAlgebra.mapDomain (⇑phi368) (MvPolynomial.X 1 : MvPolynomial (Fin 2) K) =
      AddMonoidAlgebra.single ((0 : ℤ), (1 : ℕ)) (1 : K) := by
  have h : (MvPolynomial.X 1 : MvPolynomial (Fin 2) K) =
      AddMonoidAlgebra.single (Finsupp.single 1 1) 1 := by
    rw [MvPolynomial.X, MvPolynomial.single_eq_monomial]
  rw [h, AddMonoidAlgebra.mapDomain_single]
  simp [phi368]

lemma p3_fac (K : Type*) [CommRing K] (P : MvPolynomial (Fin 4) K) :
    blowupDiagMap K P = AddMonoidAlgebra.mapDomainRingHom K phi368 (closureQuotMap K P) := by
  have e : blowupDiagMap K = (AddMonoidAlgebra.mapDomainRingHom K phi368).comp (closureQuotMap K) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [blowupDiagMap, closureQuotMap, p3_JC]
    · intro i
      fin_cases i <;>
        simp [blowupDiagMap, closureQuotMap, p3_JX0, p3_JX1, AddMonoidAlgebra.mapDomain_mul,
          AddMonoidAlgebra.single_mul_single]
  rw [e]
  rfl

lemma p3_theta (K : Type*) [CommRing K] :
    let I : Ideal (MvPolynomial (Fin 4) K) :=
      Ideal.span {MvPolynomial.X 2 - MvPolynomial.X 0,
        MvPolynomial.X 1 - MvPolynomial.X 0 * MvPolynomial.X 3}
    ((MvPolynomial.aeval (R := K) (fun i => ![Ideal.Quotient.mk I (MvPolynomial.X 0),
      Ideal.Quotient.mk I (MvPolynomial.X 3)] i)).toRingHom).comp (closureQuotMap K)
      = Ideal.Quotient.mk I := by
  intro I
  have m2 : MvPolynomial.X 2 - MvPolynomial.X 0 ∈ I :=
    Ideal.subset_span (Set.mem_insert _ _)
  have m1 : MvPolynomial.X 1 - MvPolynomial.X 0 * MvPolynomial.X 3 ∈ I :=
    Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have e2 : Ideal.Quotient.mk I (MvPolynomial.X 2) = Ideal.Quotient.mk I (MvPolynomial.X 0) :=
    Ideal.Quotient.eq.2 m2
  have e1 : Ideal.Quotient.mk I (MvPolynomial.X 1) =
      Ideal.Quotient.mk I (MvPolynomial.X 0) * Ideal.Quotient.mk I (MvPolynomial.X 3) := by
    rw [← map_mul]
    exact Ideal.Quotient.eq.2 m1
  apply MvPolynomial.ringHom_ext
  · intro a
    simp only [RingHom.comp_apply, closureQuotMap, MvPolynomial.eval₂Hom_C]
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_C,
      ← MvPolynomial.algebraMap_eq, Ideal.Quotient.mk_algebraMap]
  · intro i
    fin_cases i <;> simp [closureQuotMap, e1, e2]

lemma p3_ker (K : Type*) [CommRing K] (P : MvPolynomial (Fin 4) K) :
    closureQuotMap K P = 0 ↔
      ∃ Q₁ Q₂ : MvPolynomial (Fin 4) K,
        P = (MvPolynomial.X 2 - MvPolynomial.X 0) * Q₁ +
            (MvPolynomial.X 1 - MvPolynomial.X 0 * MvPolynomial.X 3) * Q₂ := by
  constructor
  · intro h
    have h5 := congrArg (fun f => f P) (p3_theta K)
    simp only [RingHom.comp_apply, h, map_zero] at h5
    have hm := h5.symm
    rw [Ideal.Quotient.eq_zero_iff_mem] at hm
    obtain ⟨c, d, hcd⟩ := Ideal.mem_span_pair.1 hm
    exact ⟨c, d, by rw [← hcd]; ring⟩
  · rintro ⟨Q₁, Q₂, rfl⟩
    simp [closureQuotMap]

lemma p3_iff (K : Type*) [CommRing K] (P : MvPolynomial (Fin 4) K) :
    blowupDiagMap K P = 0 ↔ closureQuotMap K P = 0 := by
  rw [p3_fac]
  constructor
  · intro h
    apply p3_J_inj K
    rw [h, map_zero]
  · intro h
    rw [h, map_zero]

lemma p3_surj (K : Type*) [CommRing K] : Function.Surjective (closureQuotMap K) := by
  have hσ : (closureQuotMap K).comp (MvPolynomial.eval₂Hom MvPolynomial.C
      (fun i => ![(MvPolynomial.X 0 : MvPolynomial (Fin 4) K), MvPolynomial.X 3] i)) =
      RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [closureQuotMap]
    · intro i
      fin_cases i <;> simp [closureQuotMap]
  intro y
  exact ⟨_, congrArg (fun f => f y) hσ⟩

lemma p3_bp0 (K : Type*) [CommRing K] :
    blowupProjMap K (MvPolynomial.X 0) = MvPolynomial.X 0 := by
  simp [blowupProjMap]

lemma p3_bp1 (K : Type*) [CommRing K] :
    blowupProjMap K (MvPolynomial.X 1) = MvPolynomial.X 0 * MvPolynomial.X 1 := by
  simp [blowupProjMap]

lemma p3_chart (K : Type*) [CommRing K] :
    (closureQuotMap K).comp (firstChartIncl K) = blowupProjMap K := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [closureQuotMap, firstChartIncl, blowupProjMap]
  · intro i
    fin_cases i <;> simp [closureQuotMap, firstChartIncl, blowupProjMap]

theorem part3 : (∀ (K : Type u) [CommRing K] [Nontrivial K],
      (∀ P : MvPolynomial (Fin 4) K,
        blowupDiagMap K P = 0 ↔
        ∃ Q₁ Q₂ : MvPolynomial (Fin 4) K,
          P = (MvPolynomial.X 2 - MvPolynomial.X 0) * Q₁ +
              (MvPolynomial.X 1 - MvPolynomial.X 0 * MvPolynomial.X 3) * Q₂) ∧
      (∀ P : MvPolynomial (Fin 4) K, blowupDiagMap K P = 0 ↔ closureQuotMap K P = 0) ∧
      Function.Surjective (closureQuotMap K) ∧
      (closureQuotMap K).comp (firstChartIncl K) = blowupProjMap K ∧
      (∃ (D : Type u) (_ : CommRing D) (q : D →+* K),
        Function.Surjective q ∧
        (∀ a b : D, q a = 0 → q b = 0 → a * b = 0) ∧
        ∃ α₀ α₁ : MvPolynomial (Fin 2) K →+* D,
          α₀.comp (blowupProjMap K) = α₁.comp (blowupProjMap K) ∧
          q.comp α₀ = q.comp α₁ ∧
          α₀ ≠ α₁) ∧
      (∃ ev : K → (MvPolynomial (Fin 2) K →+* K),
        Function.Injective ev ∧
        ∀ a : K, ev a (blowupProjMap K (MvPolynomial.X 0)) = 0 ∧
                 ev a (blowupProjMap K (MvPolynomial.X 1)) = 0) ∧
      (¬ ∃ φ : MvPolynomial (Fin 2) K →+* K,
        φ (blowupProjMap K (MvPolynomial.X 0)) = 0 ∧
        φ (blowupProjMap K (MvPolynomial.X 1)) = 1)) := by
  intro K _ _
  refine ⟨fun P => (p3_iff K P).trans (p3_ker K P), p3_iff K, p3_surj K, p3_chart K, ?_, ?_, ?_⟩
  · refine ⟨DualNumber K, inferInstance, (TrivSqZeroExt.fstHom K K K).toRingHom, ?_, ?_, ?_⟩
    · intro a
      exact ⟨TrivSqZeroExt.inl a, rfl⟩
    · intro a b ha hb
      have ha' : a.fst = 0 := ha
      have hb' : b.fst = 0 := hb
      ext <;> simp [ha', hb']
    · refine ⟨(MvPolynomial.aeval (fun i => ![(0 : DualNumber K), 0] i)).toRingHom,
        (MvPolynomial.aeval (fun i => ![(0 : DualNumber K), DualNumber.eps] i)).toRingHom,
        ?_, ?_, ?_⟩
      · apply MvPolynomial.ringHom_ext
        · intro a
          simp [blowupProjMap]
        · intro i
          fin_cases i <;> simp [blowupProjMap]
      · apply MvPolynomial.ringHom_ext
        · intro a
          simp
        · intro i
          fin_cases i <;> simp
      · intro h
        have h6 := congrArg (fun f => (f (MvPolynomial.X 1)).snd) h
        simp at h6
  · refine ⟨fun a => (MvPolynomial.aeval (fun i => ![(0 : K), a] i)).toRingHom, ?_, ?_⟩
    · intro a b h
      have h7 := congrArg (fun f => f (MvPolynomial.X 1)) h
      simpa using h7
    · intro a
      rw [p3_bp0, p3_bp1]
      simp
  · rintro ⟨ψ, h0, h1⟩
    rw [p3_bp0] at h0
    rw [p3_bp1, map_mul, h0, zero_mul] at h1
    exact zero_ne_one h1

end OMA.P368875

theorem OMA.solution : type_of% @OMA.S_mo_368875.main :=
  ⟨OMA.P368875.part1, OMA.P368875.part2, OMA.P368875.part3⟩
