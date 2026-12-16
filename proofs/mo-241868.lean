-- Upstream: statements/mo-241868.lean (declaration OMA.S_mo_241868.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_241868
import Mathlib

open OMA.S_mo_241868 MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_241868.main := by
  have key : ∀ c : NNReal, 0 < c →
      ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal ((c : ℝ) / t) = ⊤ := by
    intro c hc
    by_contra hne
    have hc' : (0 : ℝ) < c := hc
    apply not_integrableOn_Ioi_rpow (-1)
    have hI : IntegrableOn (fun t : ℝ => (c : ℝ) / t) (Set.Ioi 0) := by
      refine ⟨(measurable_const.div measurable_id).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal]
      · exact lt_top_iff_ne_top.2 hne
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact div_nonneg hc'.le (le_of_lt ht)
    refine IntegrableOn.congr_fun (hI.const_mul ((c : ℝ)⁻¹)) (fun t ht => ?_) measurableSet_Ioi
    rw [Real.rpow_neg_one]
    field_simp
  have tail : ∀ c : NNReal, 0 < c → ∀ s : ℝ, 0 < s →
      scalarTail (scalarDensity c) s = ENNReal.ofReal ((c : ℝ) / s) := by
    intro c hc s hs
    have : {x : ℝ | 0 < x ∧ s < scalarDensity c x} = Set.Ioo 0 ((c : ℝ) / s) := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_Ioo, scalarDensity]
      constructor
      · rintro ⟨hx, h⟩
        rw [lt_div_iff₀ hx] at h
        exact ⟨hx, by rw [lt_div_iff₀ hs]; linarith⟩
      · rintro ⟨hx, h⟩
        rw [lt_div_iff₀ hs] at h
        exact ⟨hx, by rw [lt_div_iff₀ hx]; linarith⟩
    rw [scalarTail, this, Real.volume_Ioo, sub_zero]
  have tail0 : ∀ c : NNReal, 0 < c → scalarTail (scalarDensity c) 0 = ⊤ := by
    intro c hc
    have hc' : (0 : ℝ) < c := hc
    have : {x : ℝ | 0 < x ∧ 0 < scalarDensity c x} = Set.Ioi 0 := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_Ioi, scalarDensity]
      exact ⟨fun h => h.1, fun h => ⟨h, div_pos hc' h⟩⟩
    rw [scalarTail, this, Real.volume_Ioi]
  have sing : ∀ c : NNReal, 0 < c → ∀ t : ℝ, 0 < t →
      scalarSingular (scalarDensity c) t = ENNReal.ofReal ((c : ℝ) / t) := by
    intro c hc t ht
    have hc' : (0 : ℝ) < c := hc
    apply le_antisymm
    · apply sInf_le
      refine ⟨(c : ℝ) / t, (div_pos hc' ht).le, rfl, ?_⟩
      rw [tail c hc _ (div_pos hc' ht), div_div_cancel₀ hc'.ne']
    · apply le_sInf
      rintro b ⟨s, hs, rfl, hb⟩
      rcases hs.lt_or_eq with hs | hs
      · rw [tail c hc s hs, ENNReal.ofReal_le_ofReal_iff ht.le] at hb
        apply ENNReal.ofReal_le_ofReal
        rw [div_le_iff₀ ht]
        rw [div_le_iff₀ hs] at hb
        linarith
      · subst hs
        rw [tail0 c hc] at hb
        exact absurd hb (by simp)
  refine ⟨?_, ?_⟩
  · intro c μ T hμ hT
    have hT' : T = ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal ((c : ℝ) / t) := by
      rw [hT, singularIntegral]
      exact setLIntegral_congr_fun measurableSet_Ioi (fun t ht => hμ t ht)
    rcases eq_or_ne c 0 with h0 | h0
    · subst h0
      simp [hT']
    · rw [hT', key c (pos_iff_ne_zero.mpr h0), if_neg h0]
      exact ⟨rfl, ⟨fun h => absurd h.symm ENNReal.coe_ne_top, fun h => absurd h h0⟩⟩
  · intro c hc
    have hc' : (0 : ℝ) < c := hc
    refine ⟨?_, tail c hc, sing c hc, ?_, key c hc, ?_⟩
    · intro r hr
      exact Filter.Eventually.of_forall (fun x => by simp only [scalarDensity]; ring)
    · rw [scalarCoreTrace, singularIntegral]
      exact setLIntegral_congr_fun measurableSet_Ioi (fun t ht => (sing c hc t ht).symm)
    · intro s hs h
      have h2 := (ae_restrict_iff' measurableSet_Ioi).1 (h 2 two_pos)
      rw [ae_iff] at h2
      have hsub : Set.Ioo 0 ((c : ℝ) / (2 * s)) ⊆ {x | ¬ (x ∈ Set.Ioi (0 : ℝ) →
          scalarProjection (scalarDensity c) s (2 * x) =
            2⁻¹ * scalarProjection (scalarDensity c) s x)} := by
        intro x hx
        simp only [Set.mem_setOf_eq, Set.mem_Ioi, _root_.not_imp]
        refine ⟨hx.1, ?_⟩
        have hx2 := hx.2
        rw [lt_div_iff₀ (by positivity)] at hx2
        have h1 : s < scalarDensity c (2 * x) := by
          simp only [scalarDensity]
          rw [lt_div_iff₀ (by linarith [hx.1])]
          linarith
        have h1' : s < scalarDensity c x := by
          simp only [scalarDensity]
          rw [lt_div_iff₀ hx.1]
          nlinarith [mul_pos hs hx.1]
        simp only [scalarProjection, if_pos h1, if_pos h1']
        norm_num
      have h3 := measure_mono_null hsub h2
      rw [Real.volume_Ioo, sub_zero, ENNReal.ofReal_eq_zero] at h3
      have : 0 < (c : ℝ) / (2 * s) := by positivity
      linarith
