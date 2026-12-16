-- Upstream: statements/mo-301068.lean (declaration OMA.S_mo_301068.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_301068
import Mathlib

open OMA.S_mo_301068

namespace OMA.Aux_mo_301068

open MeasureTheory Filter Topology

theorem graph_closed {X : Type} [MeasurableSpace X] (μ : Measure X) (f : X → ℂ) :
    IsClosed (mulGraph μ f) := by
  refine isSeqClosed_iff_isClosed.mp ?_
  intro x p hx hlim
  have h1 : Tendsto (fun n => (x n).1) atTop (𝓝 p.1) := (continuous_fst.tendsto p).comp hlim
  have h2 : Tendsto (fun n => (x n).2) atTop (𝓝 p.2) := (continuous_snd.tendsto p).comp hlim
  obtain ⟨ns1, hns1, hae1⟩ := (tendstoInMeasure_of_tendsto_Lp h1).exists_seq_tendsto_ae
  have h2' : Tendsto (fun i => (x (ns1 i)).2) atTop (𝓝 p.2) :=
    h2.comp hns1.tendsto_atTop
  obtain ⟨ns2, hns2, hae2⟩ := (tendstoInMeasure_of_tendsto_Lp h2').exists_seq_tendsto_ae
  have hall : ∀ᵐ y ∂μ, ∀ n, (x n).2 y = f y * (x n).1 y := ae_all_iff.mpr hx
  show ∀ᵐ y ∂μ, p.2 y = f y * p.1 y
  filter_upwards [hae1, hae2, hall] with y hy1 hy2 hy3
  have hy1' : Tendsto (fun i => (x (ns1 (ns2 i))).1 y) atTop (𝓝 (p.1 y)) :=
    hy1.comp hns2.tendsto_atTop
  have hy4 : Tendsto (fun i => (x (ns1 (ns2 i))).2 y) atTop (𝓝 (f y * p.1 y)) := by
    simp only [hy3]
    exact hy1'.const_mul (f y)
  exact tendsto_nhds_unique hy2 hy4

theorem graph_zero {X : Type} [MeasurableSpace X] (μ : Measure X) (f : X → ℂ) :
    ((0 : Lp ℂ 2 μ), (0 : Lp ℂ 2 μ)) ∈ mulGraph μ f := by
  show ∀ᵐ y ∂μ, (0 : Lp ℂ 2 μ) y = f y * (0 : Lp ℂ 2 μ) y
  filter_upwards [Lp.coeFn_zero ℂ 2 μ] with y hy
  have hy' : ((0 : Lp ℂ 2 μ) : X → ℂ) y = 0 := hy
  change ((0 : Lp ℂ 2 μ) : X → ℂ) y = f y * ((0 : Lp ℂ 2 μ) : X → ℂ) y
  rw [hy', mul_zero]

end OMA.Aux_mo_301068

open OMA.Aux_mo_301068 MeasureTheory Metric in
theorem OMA.solution : type_of% @OMA.S_mo_301068.main := by
  intro X Y _ _ μ ν f g _ _
  constructor
  · rintro ⟨U, hU⟩
    obtain ⟨w, e, -⟩ := exists_hilbertBasis ℂ (Lp ℂ 2 μ)
    let b : HilbertBasis w ℂ (Lp ℂ 2 ν) := HilbertBasis.ofRepr (U.symm.trans e.repr)
    have hb : ∀ i, b i = U (e i) := by
      intro i
      classical
      rw [← b.repr_symm_single, ← e.repr_symm_single]
      rfl
    refine ⟨w, e, b, fun s a c => ?_⟩
    let Φ : Lp ℂ 2 μ × Lp ℂ 2 μ → Lp ℂ 2 ν × Lp ℂ 2 ν := fun z => (U z.1, U z.2)
    have hΦ : Isometry Φ := U.isometry.prodMap U.isometry
    have himg : Φ '' mulGraph μ f = mulGraph ν g := by
      ext ⟨x', y'⟩
      constructor
      · rintro ⟨⟨u, v⟩, huv, hEq⟩
        simp only [Φ, Prod.mk.injEq] at hEq
        obtain ⟨rfl, rfl⟩ := hEq
        exact (hU u v).1 huv
      · intro h
        refine ⟨(U.symm x', U.symm y'), (hU _ _).2 ?_, ?_⟩
        · simpa using h
        · simp [Φ]
    have hsum : ∀ d : w → ℂ, ∑ i ∈ s, d i • b i = U (∑ i ∈ s, d i • e i) := by
      intro d
      simp [hb, map_sum, map_smul]
    rw [hsum a, hsum c, ← himg]
    exact (infDist_image hΦ).symm
  · rintro ⟨ι, e, b, h⟩
    classical
    let U : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 ν := e.repr.trans b.repr.symm
    have hUe : ∀ i, U (e i) = b i := by
      intro i
      show b.repr.symm (e.repr (e i)) = b i
      rw [e.repr_self, b.repr_symm_single]
    refine ⟨U, ?_⟩
    let Φ : Lp ℂ 2 μ × Lp ℂ 2 μ → Lp ℂ 2 ν × Lp ℂ 2 ν := fun z => (U z.1, U z.2)
    have hΦc : Continuous Φ := (U.continuous.comp continuous_fst).prodMk
      (U.continuous.comp continuous_snd)
    have hsum : ∀ (s : Finset ι) (d : ι → ℂ), U (∑ i ∈ s, d i • e i) = ∑ i ∈ s, d i • b i := by
      intro s d
      simp [hUe, map_sum, map_smul]
    let D : Set (Lp ℂ 2 μ × Lp ℂ 2 μ) :=
      {z | ∃ (s : Finset ι) (a c : ι → ℂ), z = (∑ i ∈ s, a i • e i, ∑ i ∈ s, c i • e i)}
    have hspan : (Submodule.span ℂ (Set.range e) : Set (Lp ℂ 2 μ)) ×ˢ
        (Submodule.span ℂ (Set.range e) : Set (Lp ℂ 2 μ)) ⊆ D := by
      rintro ⟨x, y⟩ ⟨hx, hy⟩
      obtain ⟨c1, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hx
      obtain ⟨c2, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hy
      refine ⟨c1.support ∪ c2.support, c1, c2, ?_⟩
      rw [Finsupp.sum_of_support_subset c1 Finset.subset_union_left _ (by simp),
        Finsupp.sum_of_support_subset c2 Finset.subset_union_right _ (by simp)]
    have hD : Dense D := ((Submodule.dense_iff_topologicalClosure_eq_top.mpr e.dense_span).prod
      (Submodule.dense_iff_topologicalClosure_eq_top.mpr e.dense_span)).mono hspan
    have heq : ∀ z, infDist z (mulGraph μ f) = infDist (Φ z) (mulGraph ν g) := by
      have hc1 : Continuous fun z => infDist z (mulGraph μ f) := continuous_infDist_pt _
      have hc2 : Continuous fun z => infDist (Φ z) (mulGraph ν g) :=
        (continuous_infDist_pt _).comp hΦc
      have := hc1.ext_on hD hc2 (by
        rintro z ⟨s, a, c, rfl⟩
        show _ = infDist (U _, U _) _
        rw [hsum, hsum]
        exact h s a c)
      exact fun z => congrFun this z
    intro u v
    rw [(graph_closed μ f).mem_iff_infDist_zero ⟨_, graph_zero μ f⟩,
      (graph_closed ν g).mem_iff_infDist_zero ⟨_, graph_zero ν g⟩, heq (u, v)]
