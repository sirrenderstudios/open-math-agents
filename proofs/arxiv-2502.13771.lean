-- Upstream: statements/arxiv-2502.13771.lean (declaration OMA.S_arxiv_2502_13771.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_arxiv_2502_13771
import Mathlib

open OMA.S_arxiv_2502_13771

namespace SB250213771

lemma gron {f f' : ℝ → ℝ} {K ε : ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hb : ∀ x, 0 ≤ x → f' x ≤ K * f x + ε) (t : ℝ) (ht : 0 ≤ t) :
    f t ≤ gronwallBound (f 0) K ε t := by
  have hc : ContinuousOn f (Set.Icc 0 t) := fun x _ => (hf x).continuousAt.continuousWithinAt
  have hd : ∀ x ∈ Set.Ico (0 : ℝ) t, ∀ r, f' x < r → ∃ᶠ z in nhdsWithin x (Set.Ioi x), (z - x)⁻¹ * (f z - f x) < r := by
    intro x _ r hr
    exact ((hf x).hasDerivWithinAt.liminf_right_slope_le hr).mono (fun z hz => by
      rwa [slope_def_field, div_eq_inv_mul] at hz)
  have := le_gronwallBound_of_liminf_deriv_right_le hc hd le_rfl (fun x hx => hb x hx.1) t ⟨ht, le_rfl⟩
  simpa using this

end SB250213771

open SB250213771

theorem OMA.solution : type_of% @OMA.S_arxiv_2502_13771.main := by
  have p2a : ∀ (M : ℕ) (lam u₀ : Fin M → ℝ) (d s : ℝ) (k : Fin M) (t : ℝ),
      HasDerivAt (fun τ => fracHeatSemigroup lam d s τ u₀ k)
        (-d * specFracLap lam s (fracHeatSemigroup lam d s t u₀) k) t := by
    intro M lam u₀ d s k t
    have h := ((hasDerivAt_id t).const_mul (-d * lam k ^ s)).exp.mul_const (u₀ k)
    show HasDerivAt (fun τ => Real.exp (-d * lam k ^ s * τ) * u₀ k) _ t
    convert h using 1
    all_goals first | rfl | (simp only [specFracLap, fracHeatSemigroup, id_eq]; ring)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro M lam u v s s₁ s₂ lamMin hlam hlm hle hs hs1
    refine ⟨?_, ?_, ?_⟩
    · simp only [modeDot, specFracLap]
      exact Finset.sum_congr rfl (fun k _ => by ring)
    · funext k
      simp only [specFracLap]
      rw [Real.rpow_add (hlam k)]; ring
    · simp only [fracEnergy, modeNormSq, modeDot, specFracLap]
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro k _
      have := Real.rpow_le_rpow hlm.le (hle k) hs.le
      have h0 := mul_self_nonneg (u k)
      nlinarith
  · intro M lam u₀ d s lamMin hd hs hs1 hlm hle
    refine ⟨fun k t => p2a M lam u₀ d s k t, ?_, ?_⟩
    · intro t
      have hs' := HasDerivAt.fun_sum (u := Finset.univ) (fun k _ => (p2a M lam u₀ d s k t).fun_mul (p2a M lam u₀ d s k t))
      have h := hs'.const_mul (1 / 2 : ℝ)
      refine h.congr_deriv ?_
      simp only [fracEnergy, modeDot, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun k _ => by ring)
    · intro t ht
      simp only [modeNormSq, modeDot, fracHeatSemigroup]
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro k _
      have hrp := Real.rpow_le_rpow hlm.le (hle k) hs.le
      have hle2 : -d * lam k ^ s * t + -d * lam k ^ s * t ≤ -2 * d * lamMin ^ s * t := by
        nlinarith [mul_nonneg (mul_nonneg hd.le ht) (sub_nonneg.mpr hrp)]
      calc Real.exp (-d * lam k ^ s * t) * u₀ k * (Real.exp (-d * lam k ^ s * t) * u₀ k)
          = Real.exp (-d * lam k ^ s * t + -d * lam k ^ s * t) * (u₀ k * u₀ k) := by
            rw [Real.exp_add]; ring
        _ ≤ Real.exp (-2 * d * lamMin ^ s * t) * (u₀ k * u₀ k) :=
            mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hle2) (mul_self_nonneg _)
  · intro m a mass mass' K₁ K₂ hm hb
    have hf : ∀ x, HasDerivAt (weightedMass a mass) (∑ i : Fin m, a i * mass' i x) x := by
      intro x
      show HasDerivAt (fun y => ∑ i, a i * mass i y) _ x
      exact HasDerivAt.fun_sum (fun i _ => (hm i x).const_mul (a i))
    refine ⟨?_, ?_⟩
    · intro hK1 hK2 t ht
      have := gron (K := K₁) (ε := K₂) hf hb t ht
      rw [hK1, hK2, gronwallBound_K0] at this
      simpa using this
    · intro hK1 t ht
      have := gron (K := K₁) (ε := K₂) hf hb t ht
      rw [gronwallBound_of_K_ne_0 hK1.ne'] at this
      exact this.trans_eq (by simp only; ring)
  · intro M lam u u' F d s lamMin C hd hs hs1 hlm hle hu hF hode
    refine ⟨fun k t => ?_, ?_⟩
    · set c := d * lam k ^ s with hc
      have hg : ∀ x, HasDerivAt (fun τ => Real.exp (c * τ) * u k τ) (Real.exp (c * x) * F k x) x := by
        intro x
        have h1 := ((hasDerivAt_id x).const_mul c).exp.fun_mul (hu k x)
        refine h1.congr_deriv ?_
        rw [← hode k x]; simp only [id_eq]; ring
      have hint : IntervalIntegrable (fun x => Real.exp (c * x) * F k x) MeasureTheory.volume 0 t :=
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul (hF k)).intervalIntegrable 0 t
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hg x) hint
      have e : ∫ τ in (0 : ℝ)..t, Real.exp (-d * lam k ^ s * (t - τ)) * F k τ
          = Real.exp (-c * t) * ∫ τ in (0 : ℝ)..t, Real.exp (c * τ) * F k τ := by
        rw [← intervalIntegral.integral_const_mul]
        congr 1; funext τ
        rw [← mul_assoc, ← Real.exp_add]; congr 2; rw [hc]; ring
      have h1 : Real.exp (-c * t) * Real.exp (c * t) = 1 := by rw [← Real.exp_add]; simp
      have h2 : Real.exp (-d * lam k ^ s * t) = Real.exp (-c * t) := by congr 1; rw [hc]; ring
      rw [e, hftc, h2]
      simp only [mul_zero, Real.exp_zero, one_mul]
      linear_combination (-u k t) * h1
    · intro hyp t ht
      have hN : ∀ x, HasDerivAt (fun y => modeNormSq (fun k => u k y))
          (∑ k : Fin M, (u' k x * u k x + u k x * u' k x)) x := by
        intro x
        show HasDerivAt (fun y => ∑ k, u k y * u k y) _ x
        exact HasDerivAt.fun_sum (fun k _ => (hu k x).fun_mul (hu k x))
      have hb : ∀ x, 0 ≤ x → ∑ k : Fin M, (u' k x * u k x + u k x * u' k x)
          ≤ 2 * (C - d * lamMin ^ s) * modeNormSq (fun k => u k x) + 0 := by
        intro x hx
        have hA : ∑ k : Fin M, (u' k x * u k x + u k x * u' k x)
            = 2 * ∑ k : Fin M, u k x * F k x - 2 * ∑ k : Fin M, d * lam k ^ s * (u k x * u k x) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro k _
          have := hode k x
          rw [show u' k x = F k x - d * lam k ^ s * u k x by linarith]
          ring
        have hB : d * lamMin ^ s * ∑ k : Fin M, u k x * u k x ≤ ∑ k : Fin M, d * lam k ^ s * (u k x * u k x) := by
          rw [Finset.mul_sum]
          apply Finset.sum_le_sum
          intro k _
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hlm.le (hle k) hs.le) hd.le) (mul_self_nonneg _)
        have hH := hyp x hx
        simp only [modeNormSq, modeDot] at hH ⊢
        rw [hA]
        nlinarith
      have := gron hN hb t ht
      rw [gronwallBound_ε0] at this
      exact this.trans_eq (mul_comm _ _)
