import OMAStatements.S_mo_145776

/-!
Forward direction: if `A = C ∘ B` with `C` local, take `y = C u`; locality of `C` gives `Fits`.

Backward direction: for each `u` pick `y u` with `Fits A B u (y u)`. For each `f` let
`E u f = {x | ∀ i, u i x = B f i x}`; then `y u = A f` a.e. on `E u f`. Let `D u` be an essential
union of the family `E u f` (over all `f`): a measurable set containing each `E u f` up to a null set
and contained, up to a null set, in every measurable set with that property. It is built from the
sigma-finite exhaustion `Measure.sigmaFiniteSetWRT` of the auxiliary measure
`∑ f, ∞ • volume.restrict (E u f)`. Define `C u = (D u).indicator (y u)`.
If `u = v` a.e. on `s`, then `E u f ∩ s ⊆ E v f` a.e., which by minimality gives
`D u ∩ s ⊆ D v` and `D u ∩ s ⊆ {y u = y v}` a.e.; so `C` is local. Since `E (B f) f` is everything,
`C (B f) = A f`.
-/

open MeasureTheory

namespace OMA.Sol145776

theorem ess_union {α ι : Type*} [MeasurableSpace α] (μ : Measure α) [SigmaFinite μ]
    (E : ι → Set α) (hE : ∀ i, MeasurableSet (E i)) :
    ∃ D : Set α, MeasurableSet D ∧ (∀ i, μ (E i \ D) = 0) ∧
      ∀ T : Set α, MeasurableSet T → (∀ i, μ (E i \ T) = 0) → μ (D \ T) = 0 := by
  classical
  set μ' : Measure α := Measure.sum fun i => (⊤ : ENNReal) • μ.restrict (E i) with hμ'
  set S := μ'.sigmaFiniteSetWRT μ with hSdef
  have hS : MeasurableSet S := measurableSet_sigmaFiniteSetWRT
  refine ⟨Sᶜ, hS.compl, ?_, ?_⟩
  · intro i
    rw [Set.sdiff_compl]
    have key : ∀ X : Set α, μ' X ≠ ⊤ → μ (X ∩ E i) = 0 := by
      intro X hX
      have h1 : ((⊤ : ENNReal) • μ.restrict (E i)) X ≤ μ' X :=
        Measure.le_iff'.1 (Measure.le_sum (fun i => (⊤ : ENNReal) • μ.restrict (E i)) i) X
      by_contra h
      rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply' (hE i),
        ENNReal.top_mul h] at h1
      exact hX (top_le_iff.1 h1)
    have hW : ∀ m, μ' (spanningSets (μ'.restrict S) m ∩ S) ≠ ⊤ := fun m => by
      rw [← Measure.restrict_apply (measurableSet_spanningSets _ m)]
      exact (measure_spanningSets_lt_top _ m).ne
    apply measure_mono_null (t := ⋃ m, (spanningSets (μ'.restrict S) m ∩ S) ∩ E i)
    · intro x hx
      have hx' : x ∈ ⋃ m, spanningSets (μ'.restrict S) m := by
        rw [iUnion_spanningSets]; trivial
      obtain ⟨m, hm⟩ := Set.mem_iUnion.1 hx'
      exact Set.mem_iUnion.2 ⟨m, ⟨hm, hx.2⟩, hx.1⟩
    · exact measure_iUnion_null fun m => key _ (hW m)
  · intro T hT hET
    by_contra h
    have htop := measure_eq_top_of_subset_compl_sigmaFiniteSetWRT (μ := μ') (ν := μ)
      (s := Sᶜ \ T) Set.sdiff_subset h
    rw [hμ', Measure.sum_apply _ (hS.compl.diff hT)] at htop
    have hz : ∀ i, ((⊤ : ENNReal) • μ.restrict (E i)) (Sᶜ \ T) = 0 := by
      intro i
      rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply' (hE i)]
      have : μ ((Sᶜ \ T) ∩ E i) = 0 :=
        measure_mono_null (show (Sᶜ \ T) ∩ E i ⊆ E i \ T from fun x hx => ⟨hx.2, hx.1.2⟩) (hET i)
      rw [this, mul_zero]
    simp [hz] at htop

theorem diff_null_of_ae {α : Type*} [MeasurableSpace α] {μ : Measure α} {A B : Set α}
    (h : ∀ᵐ x ∂μ, x ∈ A → x ∈ B) : μ (A \ B) = 0 := by
  apply measure_mono_null _ (ae_iff.1 h)
  intro x hx
  simp only [Set.mem_ofPred_eq]
  exact fun hc => hx.2 (hc hx.1)

theorem ae_of_diff_null {α : Type*} [MeasurableSpace α] {μ : Measure α} {A B : Set α}
    (h : μ (A \ B) = 0) : ∀ᵐ x ∂μ, x ∈ A → x ∈ B := by
  apply ae_iff.2
  apply measure_mono_null _ h
  intro x hx
  simp only [Set.mem_ofPred_eq, _root_.not_imp] at hx
  exact hx

end OMA.Sol145776

open OMA.Sol145776 in
theorem OMA.solution : type_of% @OMA.S_mo_145776.main := by
  intro n k _ _ A B
  constructor
  · rintro ⟨C, hC, hCA⟩ u
    refine ⟨C u, fun f s hs hu => ?_⟩
    rw [← hCA f]
    exact hC u (B f) s hs hu
  · intro h
    choose y hy using h
    let E : (Fin k → OMA.S_mo_145776.H n) → OMA.S_mo_145776.H n →
        Set (EuclideanSpace ℝ (Fin n)) :=
      fun u f => {x | ∀ i, u i x = B f i x}
    have hEm : ∀ u f, MeasurableSet (E u f) := by
      intro u f
      have : E u f = ⋂ i, {x | u i x = B f i x} := by
        ext x; simp [E]
      rw [this]
      exact MeasurableSet.iInter fun i =>
        measurableSet_eq_fun (Lp.stronglyMeasurable _).measurable
          (Lp.stronglyMeasurable _).measurable
    choose D hDm hD1 hD2 using fun u => ess_union volume (E u) (hEm u)
    have hyE : ∀ u f, ∀ᵐ x ∂volume, x ∈ E u f → y u x = A f x := fun u f =>
      hy u f (E u f) (hEm u f) (fun i => Filter.Eventually.of_forall fun x hx => hx i)
    let C : (Fin k → OMA.S_mo_145776.H n) → OMA.S_mo_145776.H n := fun u =>
      ((Lp.memLp (y u)).indicator (hDm u)).toLp _
    have hC : ∀ u, (C u : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume] (D u).indicator (y u) :=
      fun u => MemLp.coeFn_toLp _
    refine ⟨C, ?_, ?_⟩
    · intro u v s hs huv
      have hall := ae_all_iff.2 huv
      have hsub : ∀ u v : Fin k → OMA.S_mo_145776.H n, (∀ᵐ x ∂volume, ∀ i, x ∈ s → u i x = v i x) →
          ∀ f, ∀ᵐ x ∂volume, x ∈ E u f → x ∈ s → x ∈ E v f := by
        intro u v huv f
        filter_upwards [huv] with x hx hxE hxs i
        exact (hx i hxs).symm.trans (hxE i)
      have hall' : ∀ᵐ x ∂volume, ∀ i, x ∈ s → v i x = u i x := by
        filter_upwards [hall] with x hx i hxs
        exact (hx i hxs).symm
      have hDD : ∀ u v : Fin k → OMA.S_mo_145776.H n,
          (∀ᵐ x ∂volume, ∀ i, x ∈ s → u i x = v i x) →
          ∀ᵐ x ∂volume, x ∈ D u → x ∈ D v ∪ sᶜ := by
        intro u v huv
        apply ae_of_diff_null
        apply hD2 u _ ((hDm v).union hs.compl)
        intro f
        apply diff_null_of_ae
        filter_upwards [hsub u v huv f, ae_of_diff_null (hD1 v f)] with x h1 h2 hxE
        by_cases hxs : x ∈ s
        · exact Or.inl (h2 (h1 hxE hxs))
        · exact Or.inr hxs
      have hY : ∀ᵐ x ∂volume, x ∈ D u → x ∈ {x | y u x = y v x} ∪ sᶜ := by
        apply ae_of_diff_null
        apply hD2 u _ ((measurableSet_eq_fun (Lp.stronglyMeasurable _).measurable
          (Lp.stronglyMeasurable _).measurable).union hs.compl)
        intro f
        apply diff_null_of_ae
        filter_upwards [hsub u v hall f, hyE u f, hyE v f] with x h1 h2 h3 hxE
        by_cases hxs : x ∈ s
        · left
          show y u x = y v x
          rw [h2 hxE, h3 (h1 hxE hxs)]
        · exact Or.inr hxs
      filter_upwards [hC u, hC v, hDD u v hall, hDD v u hall', hY] with x h1 h2 h3 h4 h5 hxs
      rw [h1, h2]
      by_cases hxu : x ∈ D u
      · have hxv : x ∈ D v := (h3 hxu).resolve_right (fun h => h hxs)
        have hyy : y u x = y v x := (h5 hxu).resolve_right (fun h => h hxs)
        rw [Set.indicator_of_mem hxu, Set.indicator_of_mem hxv, hyy]
      · have hxv : x ∉ D v := fun hxv => hxu ((h4 hxv).resolve_right (fun h => h hxs))
        rw [Set.indicator_of_notMem hxu, Set.indicator_of_notMem hxv]
    · intro f
      apply Lp.ext
      filter_upwards [hC (B f), ae_of_diff_null (hD1 (B f) f), hyE (B f) f] with x h1 h2 h3
      have hx : x ∈ E (B f) f := fun i => rfl
      rw [h1, Set.indicator_of_mem (h2 hx), h3 hx]
