import OMAStatements.S_mo_472038

/-!
Characters of the Fourier-Stieltjes function algebra at infinity.

Every generator of `F` is bounded: `‖fs μ w‖ ≤ μ(ℝ)` for a finite measure `μ`, and
`‖∫ 𝐞(-(v w)) • g v‖ ≤ ∫ ‖g‖`.  Bounded functions form a subalgebra, so every `f ∈ F` is
bounded.  Given an ultrafilter `U` finer than the cocompact filter, the image ultrafilter of a
bounded `f` lives in a compact closed ball, hence converges; let `L f` be its limit.  By
uniqueness of limits in `ℂ`, `L` is additive, multiplicative and sends constants to themselves,
so it is a `ℂ`-algebra homomorphism `F → ℂ`.  Finally, if `f = ∫ 𝐞(-(v w)) • g v`, the
Riemann-Lebesgue lemma (`Real.tendsto_integral_exp_smul_cocompact`, valid for every `g`) gives
`f → 0` along the cocompact filter, hence along `U`, so `L f = 0`.
-/

open MeasureTheory Filter Topology

/-- The subalgebra of bounded functions `ℝ → ℂ`. -/
def OMA.bdd472038 : Subalgebra ℂ (ℝ → ℂ) where
  carrier := {f | ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C}
  mul_mem' := by
    rintro f g ⟨C, hC⟩ ⟨D, hD⟩
    refine ⟨C * D, fun x => ?_⟩
    rw [Pi.mul_apply, norm_mul]
    exact mul_le_mul (hC x) (hD x) (norm_nonneg _) ((norm_nonneg _).trans (hC x))
  add_mem' := by
    rintro f g ⟨C, hC⟩ ⟨D, hD⟩
    exact ⟨C + D, fun x => (norm_add_le _ _).trans (add_le_add (hC x) (hD x))⟩
  algebraMap_mem' := by
    intro r
    exact ⟨‖r‖, fun x => le_of_eq rfl⟩

theorem OMA.F_le_bdd472038 : OMA.S_mo_472038.F ≤ OMA.bdd472038 := by
  apply Algebra.adjoin_le
  apply Set.union_subset
  · rintro f ⟨μ, hμ, rfl⟩
    refine ⟨1 * μ.real Set.univ, fun w => ?_⟩
    apply norm_integral_le_of_norm_le_const
    exact Eventually.of_forall (fun v => le_of_eq (Circle.norm_coe _))
  · rintro f ⟨g, hg, rfl⟩
    refine ⟨∫ v, ‖g v‖, fun w => ?_⟩
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    apply integral_congr_ae
    exact Eventually.of_forall (fun v => Circle.norm_smul _ _)

theorem OMA.solution : type_of% @OMA.S_mo_472038.main := by
  intro U hU
  have conv : ∀ f : OMA.S_mo_472038.F, ∃ z : ℂ, Tendsto (f : ℝ → ℂ) U (𝓝 z) := by
    intro f
    obtain ⟨C, hC⟩ := OMA.F_le_bdd472038 f.2
    obtain ⟨z, -, hz⟩ := (isCompact_closedBall (0 : ℂ) C).ultrafilter_le_nhds (U.map f)
      (by
        rw [Ultrafilter.coe_map, le_principal_iff]
        exact Filter.mem_map.2 (Filter.univ_mem' (fun x => mem_closedBall_zero_iff.2 (hC x))))
    rw [Ultrafilter.coe_map] at hz
    exact ⟨z, hz⟩
  choose Lf hLf using conv
  have h1 : Lf 1 = 1 := tendsto_nhds_unique (hLf 1) tendsto_const_nhds
  have hmul : ∀ x y, Lf (x * y) = Lf x * Lf y :=
    fun x y => tendsto_nhds_unique (hLf (x * y)) ((hLf x).mul (hLf y))
  have h0 : Lf 0 = 0 := tendsto_nhds_unique (hLf 0) tendsto_const_nhds
  have hadd : ∀ x y, Lf (x + y) = Lf x + Lf y :=
    fun x y => tendsto_nhds_unique (hLf (x + y)) ((hLf x).add (hLf y))
  have hcomm : ∀ r : ℂ, Lf (algebraMap ℂ OMA.S_mo_472038.F r) = r :=
    fun r => tendsto_nhds_unique (hLf _) tendsto_const_nhds
  let L : OMA.S_mo_472038.F →ₐ[ℂ] ℂ :=
    AlgHom.mk (RingHom.mk (MonoidHom.mk (OneHom.mk Lf h1) hmul) h0 hadd) hcomm
  refine ⟨L, fun f => hLf f, ?_⟩
  intro f g hfg
  have hT : Tendsto (fun w : ℝ => ∫ v : ℝ, Real.fourierChar (-(v * w)) • g v) U (𝓝 0) :=
    (Real.tendsto_integral_exp_smul_cocompact g).mono_left hU
  exact tendsto_nhds_unique (hLf f) (hT.congr (fun w => (hfg w).symm))
