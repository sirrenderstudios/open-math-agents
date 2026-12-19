-- Upstream: statements/mo-181183.lean (declaration OMA.S_mo_181183.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_181183
import Mathlib

open OMA.S_mo_181183

namespace OMA.H_mo_181183

lemma hodge_top (p q k : ℤ) (h : k ≤ p) : hodgeFil p q k = ⊤ := by
  simp [hodgeFil, h]

lemma hodge_mid (p q k : ℤ) (h1 : p < k) (h2 : k ≤ q) :
    hodgeFil p q k = ℂ ∙ ((1 : ℂ), Complex.I) := by
  simp [hodgeFil, not_le.mpr h1, h2]

lemma hodge_bot (p q k : ℤ) (h1 : p < k) (h2 : q < k) : hodgeFil p q k = ⊥ := by
  simp [hodgeFil, not_le.mpr h1, not_le.mpr h2]

lemma rk_top : Module.finrank ℂ (⊤ : Submodule ℂ (ℂ × ℂ)) = 2 := by
  simp

lemma rk_mid : Module.finrank ℂ (ℂ ∙ ((1 : ℂ), Complex.I)) = 1 := by
  apply finrank_span_singleton
  simp

lemma gamma_top (p q k : ℤ) (h : k ≤ p) : gammaFil p q k = ⊤ := by
  simp [gammaFil, hodge_top p q k h]

lemma gamma_mid (p q k : ℤ) (h1 : p < k) (h2 : k ≤ q) : gammaFil p q k = ⊥ := by
  rw [gammaFil, hodge_mid p q k h1 h2]
  ext ⟨a, b⟩
  simp only [Submodule.mem_comap, Submodule.restrictScalars_mem, Submodule.mem_span_singleton,
    Submodule.mem_bot]
  constructor
  · rintro ⟨c, hc⟩
    have h1 := congrArg (fun z => (Prod.fst z).re) hc
    have h2 := congrArg (fun z => (Prod.snd z).re) hc
    have h3 := congrArg (fun z => (Prod.snd z).im) hc
    have h4 := congrArg (fun z => (Prod.fst z).im) hc
    simp [bettiInclusion] at h1 h2 h3 h4
    simp only [Prod.mk_eq_zero]
    constructor <;> linarith
  · intro h
    refine ⟨0, ?_⟩
    simp only [Prod.mk_eq_zero] at h
    simp [h.1, h.2, bettiInclusion]
    rfl

lemma gamma_bot (p q k : ℤ) (h1 : p < k) (h2 : q < k) : gammaFil p q k = ⊥ := by
  rw [gammaFil, hodge_bot p q k h1 h2]
  ext ⟨a, b⟩
  simp only [Submodule.mem_comap, Submodule.restrictScalars_mem, Submodule.mem_bot]
  constructor
  · intro hc
    have h1 := congrArg (fun z => (Prod.fst z).re) hc
    have h2 := congrArg (fun z => (Prod.snd z).re) hc
    simp [bettiInclusion] at h1 h2
    simp [h1, h2]
  · intro h
    simp only [Prod.mk_eq_zero] at h
    simp [h.1, h.2, bettiInclusion]

lemma rk_frob (b : Bool) : Module.finrank ℝ (frobeniusLine b) = 1 := by
  apply finrank_span_singleton
  cases b <;> simp

end OMA.H_mo_181183

open OMA.H_mo_181183

theorem OMA.solution : type_of% @OMA.S_mo_181183.main := by
  intro p q hp hq hpq
  have hq' : q = -1 - p := by omega
  subst hq'
  have hpq : p ≠ -1 - p := by omega
  -- graded ranks
  have hg_p : hodgeGrade p (-1 - p) p = 1 := by
    rw [hodgeGrade, hodge_top p _ p le_rfl, hodge_mid p _ (p + 1) (by omega) (by omega),
      rk_top, rk_mid]
    norm_num
  have hg_q : hodgeGrade p (-1 - p) (-1 - p) = 1 := by
    rw [hodgeGrade, hodge_mid p _ (-1 - p) (by omega) (by omega),
      hodge_bot p _ (-1 - p + 1) (by omega) (by omega), rk_mid]
    simp
  have gg_p : gammaGrade p (-1 - p) p = 2 := by
    rw [gammaGrade, gamma_top p _ p le_rfl, gamma_mid p _ (p + 1) (by omega) (by omega)]
    simp
  have gg_q : gammaGrade p (-1 - p) (-1 - p) = 0 := by
    rw [gammaGrade, gamma_mid p _ (-1 - p) (by omega) (by omega),
      gamma_bot p _ (-1 - p + 1) (by omega) (by omega)]
    simp
  have sg_p : ∀ b, signedGammaGrade p (-1 - p) p b = 1 := by
    intro b
    rw [signedGammaGrade, gamma_top p _ p le_rfl, gamma_mid p _ (p + 1) (by omega) (by omega)]
    rw [top_inf_eq, bot_inf_eq, rk_frob, finrank_bot]
    norm_num
  have sg_q : ∀ b, signedGammaGrade p (-1 - p) (-1 - p) b = 0 := by
    intro b
    rw [signedGammaGrade, gamma_mid p _ (-1 - p) (by omega) (by omega),
      gamma_bot p _ (-1 - p + 1) (by omega) (by omega)]
    simp
  have hI : ∀ n : ℤ, Complex.I ^ (2 * n) = (-1 : ℂ) ^ n := by
    intro n
    rw [zpow_mul]
    norm_num
  have hneg : ∀ n : ℤ, (-1 : ℂ) ^ (-n) = (-1 : ℂ) ^ n := by
    intro n
    rw [zpow_neg]
    rcases Int.even_or_odd n with h | h
    · rw [h.neg_one_zpow]; simp
    · rw [h.neg_one_zpow]; simp
  have hodd : (-1 : ℂ) ^ (-1 - 2 * p) = -1 := by
    have : Odd (-1 - 2 * p) := ⟨-p - 1, by ring⟩
    exact this.neg_one_zpow
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [deligneReal, show -1 - p - p + 1 = 2 * (-p) by ring, hI, hneg]
  · rw [deligneComplex, deligneComplexLine, deligneComplexLine,
      max_eq_right (by omega), min_eq_left (by omega), max_eq_left (by omega),
      min_eq_right (by omega), ← zpow_add₀ Complex.I_ne_zero,
      show -1 - p - p + (-1 - p - p) = 2 * (-1 - 2 * p) by ring, hI, hodd]
  · rw [fontainePerrinRiouReal, Finset.sum_pair hpq]
    simp only [filtrationTerm, hg_p, hg_q, gg_p, gg_q, sg_p, sg_q]
    rw [show p * (1 - 2) + p % 2 * 1 + (1 - p % 2) * 1 +
        ((-1 - p) * (1 - 0) + (-1 - p) % 2 * 0 + (1 - (-1 - p) % 2) * 0) = 2 * (-p) by ring,
      hI, hneg]
  · rw [fontainePerrinRiouComplex, Finset.sum_pair hpq]
    simp only [filtrationTerm, hg_p, hg_q, gg_p, gg_q]
    rw [show p * (1 - 2) + (-1 - p) * (1 - 0) = -1 - 2 * p by ring, hodd]
