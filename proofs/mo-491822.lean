-- Upstream: statements/mo-491822.lean (declaration OMA.S_mo_491822.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_491822
import Mathlib

open OMA.S_mo_491822

theorem OMA.solution : type_of% @OMA.S_mo_491822.main := by
  intro B _ _ _ M q hq hqq hsq τ hre him Φ hext hcen hpos
  set t := τ ⟨q, hq⟩ with ht
  have hΦq : Φ q = t := hext ⟨q, hq⟩
  have ht' : t = ((t.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [him])
  have ht0 : t ≠ 0 := fun h => by rw [h] at hre; simp at hre
  refine ⟨t⁻¹ • (Φ ∘ₗ (LinearMap.mulLeft ℂ q ∘ₗ LinearMap.mulRight ℂ q)), ?_, ?_, ?_, ?_⟩ <;>
    simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply, smul_eq_mul]
  · rw [hqq, hqq, hΦq, inv_mul_cancel₀ ht0]
  · intro a h1 h2
    rw [h2, h1, hext a]
  · intro a ha h1 h2 T h3 h4
    have e1 : q * (a * T * q) = a * T := by rw [mul_assoc a T q, h4, ← mul_assoc, h1]
    have e2 : q * (T * a * q) = T * a := by rw [mul_assoc T a q, h2, ← mul_assoc, h3]
    rw [e1, e2, hcen a ha T]
  · intro T
    have e : q * (star T * T * q) = star (T * q) * (T * q) := by
      rw [star_mul, hsq]
      simp only [mul_assoc]
    rw [e]
    obtain ⟨h1, h2⟩ := hpos (T * q)
    rw [ht', ← Complex.ofReal_inv, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    exact ⟨mul_nonneg (inv_nonneg.2 hre.le) h1, by rw [h2, mul_zero]⟩
