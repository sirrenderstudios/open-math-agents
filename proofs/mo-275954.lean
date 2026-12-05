import OMAStatements.S_mo_275954

/-!
# Positivity of Hilbert space martingale quadratic covariation (mo-275954)

Fix `t` and a finite set `s` of basis indices, and let `M i j = ⟪A t w (e i), e j⟫`.
For real coefficients `c`, the dyadic sums satisfy
`∑ i ∈ s, ∑ j ∈ s, c i * c j * ∑ k, inc k i * inc k j = ∑ k, (∑ i ∈ s, c i * inc k i) ^ 2 ≥ 0`.
Passing to the limit along the given subsequence, the block of `M` on `s` is positive
semidefinite for almost every `w`.

A countable dense set of times and the countably many finite sets `s` give one null set
outside which all these blocks are positive semidefinite at the dense times. Continuity of
the matrix entries in time extends this to every time. Finally, for any `x`, the partial
sums `∑ i ∈ s, e.repr x i • e i` converge to `x`. Since `A t w` is continuous,
`⟪A t w x, x⟫` is a limit of the nonnegative quadratic forms of the finite blocks.
-/

open MeasureTheory Filter Topology OMA.S_mo_275954
open scoped InnerProductSpace NNReal ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_275954.main := by
  intro Ω H m P _ _ _ _ e F X A _ _ _ _ hcont hconv
  have h1 : ∀ (t : ℝ≥0) (s : Finset ℕ), ∀ᵐ w ∂P, ∀ c : ℕ → ℝ,
      0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i * c j * ⟪A t w (e i), e j⟫_ℝ := by
    intro t s
    obtain ⟨ns, -, hns⟩ := hconv t s
    filter_upwards [hns] with w hw
    intro c
    have hT : Tendsto (fun l => ∑ i ∈ s, ∑ j ∈ s, c i * c j * ∑ k ∈ Finset.range (2^(ns l)),
        inc X e t w (ns l) k i * inc X e t w (ns l) k j) atTop
        (𝓝 (∑ i ∈ s, ∑ j ∈ s, c i * c j * ⟪A t w (e i), e j⟫_ℝ)) :=
      tendsto_finset_sum _ (fun i hi =>
        tendsto_finset_sum _ (fun j hj => (hw i hi j hj).const_mul _))
    refine ge_of_tendsto' hT (fun l => ?_)
    have key : ∑ i ∈ s, ∑ j ∈ s, c i * c j * ∑ k ∈ Finset.range (2^(ns l)),
        inc X e t w (ns l) k i * inc X e t w (ns l) k j =
        ∑ k ∈ Finset.range (2^(ns l)), (∑ i ∈ s, c i * inc X e t w (ns l) k i) ^ 2 := by
      simp only [sq, Finset.sum_mul_sum]
      simp only [Finset.mul_sum]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      refine Finset.sum_congr rfl (fun k _ => ?_)
      ring
    rw [key]
    exact Finset.sum_nonneg (fun k _ => sq_nonneg _)
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  have h2 : ∀ᵐ w ∂P, ∀ t ∈ D, ∀ s : Finset ℕ, ∀ c : ℕ → ℝ,
      0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i * c j * ⟪A t w (e i), e j⟫_ℝ := by
    rw [ae_ball_iff hDc]
    intro t _
    rw [ae_all_iff]
    exact fun s => h1 t s
  filter_upwards [h2, hcont] with w hw hc
  have h3 : ∀ (t : ℝ≥0) (s : Finset ℕ) (c : ℕ → ℝ),
      0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i * c j * ⟪A t w (e i), e j⟫_ℝ := by
    intro t s c
    have hf : Continuous (fun u => ∑ i ∈ s, ∑ j ∈ s, c i * c j * ⟪A u w (e i), e j⟫_ℝ) := by
      refine continuous_finsetSum _ (fun i _ => continuous_finsetSum _ (fun j _ => ?_))
      exact continuous_const.mul (continuous_iff_continuousAt.2 (fun u => hc u i j))
    have hsub : closure D ⊆
        {u | 0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i * c j * ⟪A u w (e i), e j⟫_ℝ} :=
      closure_minimal (fun u hu => hw u hu s c) (isClosed_le continuous_const hf)
    exact hsub (hDd.closure_eq ▸ Set.mem_univ t)
  intro t x
  have hsum := e.hasSum_repr x
  have hT : Tendsto (fun s : Finset ℕ => ⟪A t w (∑ i ∈ s, e.repr x i • e i),
      ∑ i ∈ s, e.repr x i • e i⟫_ℝ) atTop (𝓝 ⟪A t w x, x⟫_ℝ) :=
    (((A t w).continuous.tendsto x).comp hsum).inner hsum
  refine ge_of_tendsto' hT (fun s => ?_)
  refine (h3 t s (fun i => e.repr x i)).trans_eq ?_
  simp only [map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left,
    real_inner_smul_right, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  ring
