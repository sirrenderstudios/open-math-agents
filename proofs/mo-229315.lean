-- Upstream: statements/mo-229315.lean (declaration OMA.S_mo_229315.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_229315
import Mathlib

open OMA.S_mo_229315

namespace OMA.H_mo_229315

open Polynomial

theorem not_flat (k : Type) [Field k] (p : Option k) :
    ¬ Module.Flat k[X] (k[X] ⧸ chartIdeal k p) := by
  intro hflat
  set c := p.getD 0
  have hr : (X - C c : k[X]) ∈ nonZeroDivisors k[X] :=
    mem_nonZeroDivisors_of_ne_zero (X_sub_C_ne_zero c)
  have hreg := Module.Flat.isSMulRegular_of_nonZeroDivisors (M := k[X] ⧸ chartIdeal k p) hr
  have h1 : (X - C c : k[X]) • (Ideal.Quotient.mk (chartIdeal k p) 1) =
      (X - C c : k[X]) • (0 : k[X] ⧸ chartIdeal k p) := by
    rw [smul_zero]
    change Ideal.Quotient.mk (chartIdeal k p) ((X - C c) * 1) = 0
    rw [mul_one, Ideal.Quotient.eq_zero_iff_mem]
    simp [chartIdeal, c]
  have h2 := hreg h1
  rw [Ideal.Quotient.eq_zero_iff_mem] at h2
  simp [chartIdeal] at h2

end OMA.H_mo_229315

theorem OMA.solution : type_of% @OMA.S_mo_229315.main := by
  intro k _ _
  refine ⟨inferInstance, OMA.H_mo_229315.not_flat k, ?_⟩
  rintro ⟨D, hD, hflat⟩
  have hD0 : D = 0 := by
    ext p
    by_contra hp
    exact OMA.H_mo_229315.not_flat k p (hflat p hp)
  subst hD0
  let φ : (Option k →₀ ℤ) →ₗ[ℤ] ℤ := Finsupp.linearCombination ℤ (fun _ => (1 : ℤ))
  have hle : principalDivisors k ≤ LinearMap.ker φ := by
    rw [principalDivisors, Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    simp [φ]
  have := hle hD
  simp [φ] at this
