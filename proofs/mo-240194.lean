-- Upstream: statements/mo-240194.lean (declaration OMA.S_mo_240194.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_240194
import Mathlib

open OMA.S_mo_240194
open Set
open scoped ContDiff

theorem OMA.solution : type_of% @OMA.S_mo_240194.main := by
  let ψ : ℝ → ℝ := fun x => Real.smoothTransition (4 * x - 1)
  let g : ℝ → ℂ := fun x => Complex.exp (((Real.pi / 2 * ψ x : ℝ) : ℂ) * Complex.I)
  have hψ : ContDiff ℝ ∞ ψ :=
    (Real.smoothTransition.contDiff (n := ⊤)).comp (by fun_prop)
  have hz : ∀ x : ℝ, x ≤ 1 / 4 → g x = 1 := by
    intro x hx
    have : ψ x = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    show Complex.exp (((Real.pi / 2 * ψ x : ℝ) : ℂ) * Complex.I) = 1
    rw [this]; simp
  have ho : ∀ x : ℝ, 1 / 2 ≤ x → g x = Complex.I := by
    intro x hx
    have : ψ x = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    show Complex.exp (((Real.pi / 2 * ψ x : ℝ) : ℂ) * Complex.I) = Complex.I
    rw [this, mul_one]; push_cast
    exact Complex.exp_pi_div_two_mul_I
  have g0 : g 0 = 1 := hz 0 (by norm_num)
  have g1 : g 1 = Complex.I := ho 1 (by norm_num)
  refine ⟨g, -1, 1, -Complex.I, ?_, ?_, ⟨1 / 4, by norm_num, by norm_num, ?_, ?_⟩,
    by simp, by simp, by simp, ?_, ?_, ?_⟩
  · have : ContDiff ℝ ∞ (fun x : ℝ => (((Real.pi / 2 * ψ x : ℝ) : ℂ) * Complex.I)) := by
      have h1 : ContDiff ℝ ∞ (fun x : ℝ => ((Real.pi / 2 * ψ x : ℝ) : ℂ)) :=
        Complex.ofRealCLM.contDiff.comp (contDiff_const.mul hψ)
      exact h1.mul contDiff_const
    exact Complex.contDiff_exp.comp this
  · intro x
    exact Complex.norm_exp_ofReal_mul_I _
  · intro x hx
    rw [g0]; exact hz x hx.2
  · intro x hx
    rw [g1]; exact ho x (by linarith [hx.1])
  · rintro ⟨v1, v2⟩
    simp only [graphProjection, star_one, one_mul, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, -⟩
      have : v1 = v2 := by linear_combination -2 * h1
      subst this
      exact ⟨fun _ => v1, contDiff_const, fun x _ => by simp [intervalDirac], rfl⟩
    · rintro ⟨f, hf, hD, hfv⟩
      have hdiff : Differentiable ℝ f := hf.differentiable (by simp)
      have hconst := constant_of_has_deriv_right_zero (f := f) (a := 0) (b := 1)
        hdiff.continuous.continuousOn (fun x hx => by
          have h0 : deriv f x = 0 := by
            have := hD x (Ico_subset_Icc_self hx)
            simp only [intervalDirac, mul_eq_zero, Complex.I_ne_zero, false_or] at this
            exact this
          have := (hdiff x).hasDerivAt
          rw [h0] at this
          exact this.hasDerivWithinAt) 1 (by simp)
      simp only [Prod.mk.injEq] at hfv
      rw [← hfv.1, ← hfv.2, hconst]
      constructor <;> ring
  · rintro ⟨v1, v2⟩
    simp only [graphProjection, boundaryAction, g0, g1, Prod.mk.injEq]
    constructor
    · simp [Complex.ext_iff]
    · ring_nf
  · simp only [tripleIndex, star_neg, star_one, mul_neg, mul_one, neg_neg]
    rw [Complex.arg_I, Complex.arg_neg_one, Complex.arg_neg_I]
    have : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
    intro h
    linarith [Real.pi_pos]
