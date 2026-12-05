import OMAStatements.S_mo_221017
import Mathlib

/-!
Proof for mo-221017 (fixed-objective moment problem has a minimizer with `k + 1` atoms).

Let `Φ x = (g 0 x, ..., g (k-1) x, f x) ∈ ℝ^(k+1)`.

* By Carathéodory, every point of the convex hull of `range Φ` is a convex combination of at
  most `k + 2` points of `range Φ`, so this hull equals the continuous image `C` of the compact
  set `X^(k+2) × stdSimplex`, hence it is compact.
* For a feasible probability measure `μ`, the vector `∫ Φ dμ` lies in the closed convex set
  `closure (convexHull (range Φ)) ⊆ C` and satisfies the constraints.
* Minimize the last coordinate over the compact nonempty set `S` of points of `C` satisfying the
  constraints, at a point `y`. Then `y_last ≤ ∫ f dμ` for every feasible `μ`.
* Write `y` by Carathéodory with affinely independent points and positive weights. If there are
  `k + 2` points they form an affine basis of `ℝ^(k+1)` and `y` has positive barycentric
  coordinates, so `y` is interior to their convex hull and `y - t e_last` is still in `S` for
  small `t > 0`, contradicting minimality. So at most `k + 1` points are used; pad with zero
  weights.
-/

open MeasureTheory

namespace OMA.Aux221017

theorem pad {X E : Type} [AddCommGroup E] [Module ℝ E] (Φ : X → E) (x0 : X) (n : ℕ)
    {ι : Type} [Fintype ι] (hcard : Fintype.card ι ≤ n) (z : ι → E) (w : ι → ℝ)
    (hz : Set.range z ⊆ Set.range Φ) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) :
    ∃ (x : Fin n → X) (w' : Fin n → ℝ), (∀ j, 0 ≤ w' j) ∧ ∑ j, w' j = 1 ∧
      ∑ j, w' j • Φ (x j) = ∑ i, w i • z i := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ι ≤ Fintype.card (Fin n) by simpa using hcard)
  have hpre : ∀ i, ∃ x, Φ x = z i := fun i => hz ⟨i, rfl⟩
  choose pre hpre using hpre
  refine ⟨Function.extend e pre (fun _ => x0), Function.extend e w 0, ?_, ?_, ?_⟩
  · intro j
    by_cases hj : ∃ i, e i = j
    · obtain ⟨i, rfl⟩ := hj
      rw [e.injective.extend_apply]
      exact hw0 i
    · rw [Function.extend_apply' _ _ _ hj]
      simp
  · rw [← hw1]
    symm
    refine Fintype.sum_of_injective e e.injective _ _ (fun j hj => ?_) (fun i => ?_)
    · rw [Function.extend_apply' _ _ _ (by simpa [Set.mem_range] using hj)]
      simp
    · rw [e.injective.extend_apply]
  · symm
    refine Fintype.sum_of_injective e e.injective _ _ (fun j hj => ?_) (fun i => ?_)
    · rw [Function.extend_apply' _ _ _ (by simpa [Set.mem_range] using hj)]
      simp
    · rw [e.injective.extend_apply, e.injective.extend_apply, hpre]

end OMA.Aux221017

theorem OMA.solution : type_of% @OMA.S_mo_221017.main := by
  intro X _ _ _ _ k f g hf hg ⟨μ0, hμ0⟩
  classical
  have : IsProbabilityMeasure μ0 := hμ0.1
  obtain ⟨x0⟩ := nonempty_of_isProbabilityMeasure μ0
  let Φ : X → (Fin (k + 1) → ℝ) := fun x => Fin.snoc (fun i => g i x) (f x)
  have hΦs : ∀ x (i : Fin k), Φ x i.castSucc = g i x := by
    intro x i
    simp [Φ]
  have hΦl : ∀ x, Φ x (Fin.last k) = f x := by
    intro x
    simp [Φ]
  have hΦc : Continuous Φ := by
    refine continuous_pi fun c => ?_
    induction c using Fin.lastCases with
    | last => simpa [hΦl] using hf
    | cast i => simpa [hΦs] using hg i
  have hco : ∀ {n : ℕ} (x : Fin n → X) (w : Fin n → ℝ) (c : Fin (k + 1)),
      (∑ j, w j • Φ (x j)) c = ∑ j, w j * Φ (x j) c := by
    intro n x w c
    simp [Finset.sum_apply]
  have hfin : Module.finrank ℝ (Fin (k + 1) → ℝ) = k + 1 := Module.finrank_fin_fun ℝ
  let C : Set (Fin (k + 1) → ℝ) :=
    (fun p : (Fin (k + 2) → X) × (Fin (k + 2) → ℝ) => ∑ j, p.2 j • Φ (p.1 j)) ''
      (Set.univ ×ˢ stdSimplex ℝ (Fin (k + 2)))
  have hCc : IsCompact C := by
    refine (isCompact_univ.prod (isCompact_stdSimplex ℝ (Fin (k + 2)))).image ?_
    exact continuous_finsetSum _ fun j _ =>
      ((continuous_apply j).comp continuous_snd).smul
        (hΦc.comp ((continuous_apply j).comp continuous_fst))
  have hcar : ∀ y ∈ convexHull ℝ (Set.range Φ), ∃ (ι : Type) (_ : Fintype ι)
      (z : ι → (Fin (k + 1) → ℝ)) (w : ι → ℝ), Set.range z ⊆ Set.range Φ ∧
      AffineIndependent ℝ z ∧ (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i • z i = y ∧
      Fintype.card ι ≤ k + 2 := by
    intro y hy
    obtain ⟨ι, _, z, w, h1, h2, h3, h4, h5⟩ := eq_pos_convex_span_of_mem_convexHull hy
    refine ⟨ι, inferInstance, z, w, h1, h2, h3, h4, h5, ?_⟩
    have := h2.card_le_finrank_succ
    have h' := Submodule.finrank_le (vectorSpan ℝ (Set.range z))
    omega
  have hhullC : convexHull ℝ (Set.range Φ) ⊆ C := by
    intro y hy
    obtain ⟨ι, _, z, w, h1, -, h3, h4, h5, hc⟩ := hcar y hy
    obtain ⟨x, w', hw0, hw1, hs⟩ :=
      OMA.Aux221017.pad Φ x0 (k + 2) hc z w h1 (fun i => (h3 i).le) h4
    exact ⟨(x, w'), ⟨Set.mem_univ _, hw0, hw1⟩, hs.trans h5⟩
  have hChull : C ⊆ convexHull ℝ (Set.range Φ) := by
    rintro _ ⟨⟨x, w⟩, ⟨-, hw0, hw1⟩, rfl⟩
    exact (convex_convexHull ℝ _).sum_mem (fun j _ => hw0 j) hw1
      (fun j _ => subset_convexHull ℝ _ ⟨x j, rfl⟩)
  have hint : ∀ μ : Measure X, IsProbabilityMeasure μ →
      (∫ x, Φ x ∂μ) ∈ C ∧ ∀ c, (∫ x, Φ x ∂μ) c = ∫ x, Φ x c ∂μ := by
    intro μ hμ
    have hInt : ∀ {F : X → Fin (k + 1) → ℝ}, Continuous F → Integrable F μ := fun hF =>
      hF.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact
    have hIntc : ∀ {F : X → ℝ}, Continuous F → Integrable F μ := fun hF =>
      hF.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact
    refine ⟨?_, fun c => eval_integral (fun i => hIntc ((continuous_apply i).comp hΦc)) c⟩
    have hmem : (∫ x, Φ x ∂μ) ∈ closure (convexHull ℝ (Set.range Φ)) :=
      Convex.integral_mem (convex_convexHull ℝ _).closure isClosed_closure
        (Filter.Eventually.of_forall fun x => subset_closure (subset_convexHull ℝ _ ⟨x, rfl⟩))
        (hInt hΦc)
    exact closure_minimal hhullC hCc.isClosed hmem
  let S : Set (Fin (k + 1) → ℝ) := C ∩ {y | ∀ i : Fin k, y i.castSucc ≤ 0}
  have hSc : IsCompact S := by
    refine hCc.inter_right ?_
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le (continuous_apply _) continuous_const
  have hfeasS : ∀ μ : Measure X, OMA.S_mo_221017.feasible X k g μ →
      (∫ x, Φ x ∂μ) ∈ S ∧ (∫ x, Φ x ∂μ) (Fin.last k) = ∫ x, f x ∂μ := by
    intro μ hμ
    obtain ⟨hC, hcoord⟩ := hint μ hμ.1
    refine ⟨⟨hC, fun i => ?_⟩, ?_⟩
    · rw [hcoord]
      simpa [hΦs] using hμ.2 i
    · rw [hcoord]
      simp [hΦl]
  have hSne : S.Nonempty := ⟨_, (hfeasS μ0 hμ0).1⟩
  obtain ⟨ys, ⟨hysC, hysS⟩, hmin⟩ :=
    hSc.exists_isMinOn hSne (continuous_apply (Fin.last k)).continuousOn
  have hopt : ∀ μ : Measure X, OMA.S_mo_221017.feasible X k g μ →
      ys (Fin.last k) ≤ ∫ x, f x ∂μ := by
    intro μ hμ
    obtain ⟨hS, hl⟩ := hfeasS μ hμ
    rw [← hl]
    exact isMinOn_iff.mp hmin _ hS
  obtain ⟨ι, _, z, w, h1, h2, h3, h4, h5, hc⟩ := hcar ys (hChull hysC)
  have hle : Fintype.card ι ≤ k + 1 := by
    by_contra hcon
    have hspan : affineSpan ℝ (Set.range z) = ⊤ :=
      h2.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by rw [hfin]; omega)
    let b : AffineBasis ι ℝ (Fin (k + 1) → ℝ) := ⟨z, h2, hspan⟩
    have hcoord : ∀ i, b.coord i ys = w i := by
      intro i
      have hys : ys = Finset.univ.affineCombination ℝ b w := by
        rw [Finset.affineCombination_eq_linear_combination _ _ _ h4]
        exact h5.symm
      rw [hys, b.coord_apply_combination_of_mem (Finset.mem_univ i) h4]
    have hin : ys ∈ interior (convexHull ℝ (Set.range b)) := by
      rw [b.interior_convexHull]
      intro i
      rw [hcoord]
      exact h3 i
    let e : Fin (k + 1) → ℝ := Pi.single (Fin.last k) 1
    have hcont : Continuous (fun t : ℝ => ys - t • e) := by fun_prop
    have hmem : (fun t : ℝ => ys - t • e) ⁻¹' interior (convexHull ℝ (Set.range b)) ∈
        nhds (0 : ℝ) :=
      hcont.continuousAt.preimage_mem_nhds (by simpa using isOpen_interior.mem_nhds hin)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hmem
    have hd : dist (ε / 2) (0 : ℝ) < ε := by
      rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
      linarith
    have hy' : ys - (ε / 2) • e ∈ convexHull ℝ (Set.range Φ) :=
      convexHull_mono h1 (interior_subset (hball hd))
    have hyS : ys - (ε / 2) • e ∈ S := by
      refine ⟨hhullC hy', fun i => ?_⟩
      have hne : (i.castSucc : Fin (k + 1)) ≠ Fin.last k := Fin.castSucc_ne_last i
      simpa [e, Pi.single_apply, hne] using hysS i
    have := isMinOn_iff.mp hmin _ hyS
    simp [e] at this
    linarith
  obtain ⟨x, w', hw0, hw1, hs⟩ :=
    OMA.Aux221017.pad Φ x0 (k + 1) hle z w h1 (fun i => (h3 i).le) h4
  rw [h5] at hs
  refine ⟨x, w', hw0, hw1, fun i => ?_, fun μ hμ => ?_⟩
  · have := congrFun hs i.castSucc
    rw [hco] at this
    simp only [hΦs] at this
    rw [this]
    exact hysS i
  · have := congrFun hs (Fin.last k)
    rw [hco] at this
    simp only [hΦl] at this
    rw [this]
    exact hopt μ hμ
