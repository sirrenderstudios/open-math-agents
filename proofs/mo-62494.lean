import OMAStatements.S_mo_62494
import Mathlib

open OMA.S_mo_62494

theorem OMA.solution : type_of% @OMA.S_mo_62494.main := by
  intro X N s z w
  have hre : ∀ x : X, (bergmanKernel s x x).re = ∑ i : Fin N, ‖s i x‖ ^ 2 := by
    intro x
    simp only [bergmanKernel, Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have h4 : ‖bergmanKernel s z w‖ ^ 2 ≤ (bergmanKernel s z z).re * (bergmanKernel s w w).re := by
    rw [hre, hre]
    have h1 : ‖bergmanKernel s z w‖ ≤ ∑ i : Fin N, ‖s i z‖ * ‖s i w‖ := by
      simp only [bergmanKernel]
      refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
      rw [norm_mul, norm_star]
    calc ‖bergmanKernel s z w‖ ^ 2 ≤ (∑ i : Fin N, ‖s i z‖ * ‖s i w‖) ^ 2 := by gcongr
      _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  refine ⟨?_, ?_, ?_, h4, fun m => ?_⟩
  · simp only [bergmanKernel, star_sum, star_mul', star_star]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  · rw [hre]; exact Finset.sum_nonneg fun i _ => sq_nonneg _
  · simp only [bergmanKernel, Complex.im_sum]
    exact Finset.sum_eq_zero fun i _ => by
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_im]
  · rw [norm_pow, ← pow_mul, mul_comm m 2, pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (sq_nonneg _) h4 m
