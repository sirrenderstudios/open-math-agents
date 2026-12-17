-- Upstream: statements/mo-500643.lean (declaration OMA.S_mo_500643.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_500643
import Mathlib

open OMA.S_mo_500643

namespace OMA.H_mo_500643

open MeasureTheory Metric
open scoped ENNReal

noncomputable def φ (y : Plane) : ℝ≥0∞ := ENNReal.ofReal (1 / ‖y‖ ^ 2)

noncomputable def K (s : ℝ) : ℝ≥0∞ := ∫⁻ y in ball (0 : Plane) s, φ y

theorem φ_meas : Measurable φ := by
  unfold φ; fun_prop

theorem frk : Module.finrank ℝ Plane = 2 := by simp

theorem scale (s : ℝ) (hs : 0 < s) : K s = K 1 := by
  have hmap := Measure.map_addHaar_smul (volume : Measure Plane) hs.ne'
  rw [frk] at hmap
  have hF : Measurable ((ball (0 : Plane) s).indicator φ) :=
    φ_meas.indicator measurableSet_ball
  have h1 := lintegral_map (μ := (volume : Measure Plane)) hF
    (measurable_const_smul s : Measurable fun z : Plane => s • z)
  rw [hmap, lintegral_smul_measure, lintegral_indicator measurableSet_ball] at h1
  have hpt : ∀ z : Plane, (ball (0 : Plane) s).indicator φ (s • z) =
      ENNReal.ofReal ((s ^ 2)⁻¹) * (ball (0 : Plane) 1).indicator φ z := by
    intro z
    have hiff : s • z ∈ ball (0 : Plane) s ↔ z ∈ ball (0 : Plane) 1 := by
      simp only [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hs.le]
      constructor
      · intro h; nlinarith
      · intro h; nlinarith
    by_cases hz : z ∈ ball (0 : Plane) 1
    · rw [Set.indicator_of_mem (hiff.mpr hz), Set.indicator_of_mem hz, φ, φ,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [norm_smul, Real.norm_of_nonneg hs.le]
      field_simp
    · rw [Set.indicator_of_notMem (fun h => hz (hiff.mp h)), Set.indicator_of_notMem hz, mul_zero]
  simp_rw [hpt] at h1
  rw [lintegral_const_mul _ (φ_meas.indicator measurableSet_ball),
    lintegral_indicator measurableSet_ball] at h1
  have hpos : ENNReal.ofReal (|(s ^ 2)⁻¹|) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
  rw [abs_of_pos (by positivity)] at h1 hpos
  exact (ENNReal.mul_right_inj hpos ENNReal.ofReal_ne_top).mp h1

theorem K_top : K 1 = ⊤ := by
  by_contra hne
  have hV0 : volume (ball (0 : Plane) 1) ≠ 0 := (measure_ball_pos volume 0 one_pos).ne'
  have hVt : volume (ball (0 : Plane) 1) ≠ ⊤ := measure_ball_lt_top.ne
  have hsplit : K 1 = K (1 / 2) + ∫⁻ y in ball (0 : Plane) 1 \ ball 0 (1 / 2), φ y := by
    unfold K
    rw [← lintegral_inter_add_sdiff (μ := volume) φ (ball (0 : Plane) 1)
      (measurableSet_ball : MeasurableSet (ball (0 : Plane) (1 / 2)))]
    rw [Set.inter_eq_right.mpr (ball_subset_ball (by norm_num))]
  have hD : volume (ball (0 : Plane) 1 \ ball 0 (1 / 2)) ≤
      ∫⁻ y in ball (0 : Plane) 1 \ ball 0 (1 / 2), φ y := by
    calc volume (ball (0 : Plane) 1 \ ball 0 (1 / 2))
        = ∫⁻ _ in ball (0 : Plane) 1 \ ball 0 (1 / 2), (1 : ℝ≥0∞) := by
          rw [setLIntegral_const, one_mul]
      _ ≤ _ := by
          apply setLIntegral_mono φ_meas
          intro y hy
          obtain ⟨h1, h2⟩ := hy
          rw [mem_ball_zero_iff] at h1
          rw [mem_ball_zero_iff, not_lt] at h2
          unfold φ
          rw [ENNReal.one_le_ofReal, one_le_div (by positivity)]
          nlinarith [norm_nonneg y]
  rw [scale (1 / 2) (by norm_num)] at hsplit
  have hX : ∫⁻ y in ball (0 : Plane) 1 \ ball 0 (1 / 2), φ y = 0 := by
    exact (ENNReal.add_right_inj hne).mp (by rw [add_zero]; exact hsplit.symm)
  rw [hX, nonpos_iff_eq_zero] at hD
  have hle : volume (ball (0 : Plane) 1) ≤ volume (ball (0 : Plane) (1 / 2)) := by
    calc volume (ball (0 : Plane) 1)
        ≤ volume (ball (0 : Plane) (1 / 2) ∪ (ball (0 : Plane) 1 \ ball 0 (1 / 2))) :=
          measure_mono (fun y hy => by
            by_cases h : y ∈ ball (0 : Plane) (1 / 2)
            exacts [Or.inl h, Or.inr ⟨hy, h⟩])
      _ ≤ _ + _ := measure_union_le _ _
      _ = _ := by rw [hD, add_zero]
  rw [Measure.addHaar_ball volume (0 : Plane) (r := 1 / 2) (by norm_num), frk] at hle
  have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hVt) hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)] at h1
  have h2 := ENNReal.toReal_pos hV0 hVt
  nlinarith

noncomputable def f0 : Plane → ℂ := (ball (0 : Plane) (1 / 2)).indicator (fun _ => (1 : ℂ))

theorem pot_top (x : Plane) (hx : x ∈ ball (0 : Plane) (1 / 4)) : potential f0 x = ⊤ := by
  apply eq_top_iff.mpr
  rw [← K_top, ← scale (1 / 4) (by norm_num)]
  unfold K potential
  calc ∫⁻ y in ball (0 : Plane) (1 / 4), φ y
      = ∫⁻ y in ball (0 : Plane) (1 / 4), ENNReal.ofReal (‖f0 (x - y)‖ ^ 3 / ‖y‖ ^ 2) := by
        apply setLIntegral_congr_fun measurableSet_ball
        intro y hy
        have hxy : x - y ∈ ball (0 : Plane) (1 / 2) := by
          rw [mem_ball_zero_iff] at hx hy ⊢
          calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le _ _
            _ < 1 / 2 := by linarith
        have hf : f0 (x - y) = 1 := Set.indicator_of_mem hxy _
        show φ y = ENNReal.ofReal (‖f0 (x - y)‖ ^ 3 / ‖y‖ ^ 2)
        rw [hf, φ]
        simp
    _ ≤ _ := setLIntegral_le_lintegral _ _

theorem ess_top : essSup (potential f0) volume = ⊤ := by
  by_contra h
  have hae := ENNReal.ae_le_essSup (μ := volume) (potential f0)
  rw [ae_iff] at hae
  have hsub : ball (0 : Plane) (1 / 4) ⊆
      {x | ¬ potential f0 x ≤ essSup (potential f0) volume} := by
    intro x hx
    simp only [Set.mem_ofPred_eq, pot_top x hx, top_le_iff]
    exact h
  have := measure_mono_null hsub hae
  exact (measure_ball_pos volume (0 : Plane) (by norm_num : (0 : ℝ) < 1 / 4)).ne' this

end OMA.H_mo_500643

open MeasureTheory Metric OMA.H_mo_500643 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_500643.main) := by
  rintro ⟨C, hC, h⟩
  have hmeas : Measurable f0 := measurable_const.indicator measurableSet_ball
  have hfin : volume (ball (0 : Plane) (1 / 2)) ≠ ⊤ := measure_ball_lt_top.ne
  have hLinf : eLpNorm f0 ⊤ volume < ⊤ :=
    (memLp_indicator_const ⊤ measurableSet_ball (1 : ℂ) (Or.inr hfin)).eLpNorm_lt_top
  have hsupp : ∀ t s, f0 t ≠ 0 → f0 s ≠ 0 → ‖t‖ ^ 2 + ‖s‖ ^ 2 ≤ 1 := by
    intro t s ht hs
    have ht' : t ∈ ball (0 : Plane) (1 / 2) := by
      by_contra hh; exact ht (Set.indicator_of_notMem hh _)
    have hs' : s ∈ ball (0 : Plane) (1 / 2) := by
      by_contra hh; exact hs (Set.indicator_of_notMem hh _)
    rw [mem_ball_zero_iff] at ht' hs'
    nlinarith [norm_nonneg t, norm_nonneg s]
  have key := h f0 hmeas hLinf hsupp
  have hg : (fun x => ‖f0 x‖ ^ 3) = (ball (0 : Plane) (1 / 2)).indicator (fun _ => (1 : ℝ)) := by
    funext x
    by_cases hx : x ∈ ball (0 : Plane) (1 / 2)
    · have hf : f0 x = 1 := Set.indicator_of_mem hx _
      rw [hf, Set.indicator_of_mem hx]
      simp
    · have hf : f0 x = 0 := Set.indicator_of_notMem hx _
      rw [hf, Set.indicator_of_notMem hx]
      simp
  rw [hg, ess_top] at key
  have h1 : eLpNorm ((ball (0 : Plane) (1 / 2)).indicator (fun _ => (1 : ℝ))) 1 volume ≠ 0 := by
    rw [eLpNorm_indicator_const measurableSet_ball one_ne_zero ENNReal.one_ne_top]
    simp only [enorm_one, ENNReal.toReal_one, div_one, ENNReal.rpow_one, one_mul]
    exact (measure_ball_pos volume (0 : Plane) (by norm_num : (0 : ℝ) < 1 / 2)).ne'
  rw [ENNReal.mul_top h1, top_le_iff] at key
  have h3 : eLpNorm f0 3 volume < ⊤ :=
    (memLp_indicator_const 3 measurableSet_ball (1 : ℂ) (Or.inr hfin)).eLpNorm_lt_top
  have h4 : eLpNorm ((ball (0 : Plane) (1 / 2)).indicator (fun _ => (1 : ℝ))) 3 volume < ⊤ :=
    (memLp_indicator_const 3 measurableSet_ball (1 : ℝ) (Or.inr hfin)).eLpNorm_lt_top
  have h5 : C * eLpNorm f0 3 volume ^ 3 *
      eLpNorm ((ball (0 : Plane) (1 / 2)).indicator (fun _ => (1 : ℝ))) 3 volume < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.mul_lt_top hC (ENNReal.pow_lt_top h3)) h4
  exact h5.ne key
