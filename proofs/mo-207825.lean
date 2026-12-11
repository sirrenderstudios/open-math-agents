-- Upstream: statements/mo-207825.lean (declaration OMA.S_mo_207825.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_207825
import Mathlib

open OMA.S_mo_207825 in
theorem OMA.solution : type_of% @OMA.S_mo_207825.main := by
  intro F _
  refine ⟨?_, ?_, ?_⟩
  · intro a u ha
    have hi : a * a⁻¹ = 1 := mul_inv_cancel₀ ha
    have hi' : a⁻¹ * a = 1 := inv_mul_cancel₀ ha
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [matDet, slW0]
    · simp [matDet, slUpper]
    · simp [matDet, slLower]
    · simp [matDet, slDiag, hi]
    · funext i j; fin_cases i <;> fin_cases j <;> simp [matMul, slW0, slW0Inv, matId]
    · funext i j; fin_cases i <;> fin_cases j <;> simp [matMul, slW0, slW0Inv, matId]
    · funext i j; fin_cases i <;> fin_cases j <;> simp [matMul, slW0, slUpper, slDiag, slLower] <;> field_simp
    · funext i j; fin_cases i <;> fin_cases j <;> simp [matMul, slDiag, slLower] <;> field_simp
    · funext i j; fin_cases i <;> fin_cases j <;> simp [matMul, slW0, slW0Inv, slUpper, slLower]
    · field_simp
  · intro x hx
    have hi : x * x⁻¹ = 1 := mul_inv_cancel₀ hx
    have hi' : x⁻¹ * x = 1 := inv_mul_cancel₀ hx
    have hxi : x⁻¹ ≠ 0 := inv_ne_zero hx
    have hdK : matDet (iwasawaK x) = 1 := by simp [matDet, iwasawaK]
    have hdecomp : slLower x = matMul (slBorel x⁻¹ x) (iwasawaK x) := by
      funext i j; fin_cases i <;> fin_cases j <;>
        simp [matMul, slBorel, slDiag, slUpper, iwasawaK, slLower] <;> field_simp <;> ring
    refine ⟨?_, hdK, hdecomp, ?_⟩
    · simp [matDet, slBorel, matMul, slDiag, slUpper, hi, hi']
    · intro inO χ f0 h0 h1 hm1 hB hK
      have hmI : ∀ g : Mat2 F, matMul matId g = g := by
        intro g; funext i j; fin_cases i <;> fin_cases j <;> simp [matMul, matId]
      refine ⟨fun hO => ?_, fun hO => ?_⟩
      · have hdL : matDet (slLower x) = 1 := by simp [matDet, slLower]
        have := hK matId (slLower x) hdL (by
          intro i j; fin_cases i <;> fin_cases j <;> simp [slLower] <;> assumption)
        rw [hmI] at this
        exact this
      · have h1' := hB x⁻¹ x (iwasawaK x) hxi
        have h2 := hK matId (iwasawaK x) hdK (by
          intro i j; fin_cases i <;> fin_cases j <;> simp [iwasawaK] <;> assumption)
        rw [hmI] at h2
        rw [hdecomp, h1', h2]
  · intro q z n
    have key : ∀ w : F, shellWhittaker q w n = (1 - q⁻¹ * w) * (∑ k ∈ Finset.range (2 * n + 1), w ^ k) := by
      intro w
      have hA : ∑ k ∈ Finset.range (2 * n + 1), w ^ k = ∑ k ∈ Finset.range (2 * n), w ^ (k + 1) + 1 := by
        rw [Finset.sum_range_succ']; simp
      have hB : w * ∑ k ∈ Finset.range (2 * n + 1), w ^ k = ∑ k ∈ Finset.range (2 * n), w ^ (k + 1) + w ^ (2 * n + 1) := by
        rw [Finset.mul_sum, Finset.sum_range_succ]
        simp [pow_succ']
      unfold shellWhittaker
      rw [← Finset.mul_sum]
      linear_combination (-1 : F) * hA + q⁻¹ * hB
    refine ⟨key z, ?_, ?_⟩
    · rw [key z]
      have := geom_sum_mul_neg z (2 * n + 1)
      calc (1 - z) * ((1 - q⁻¹ * z) * ∑ k ∈ Finset.range (2 * n + 1), z ^ k)
          = (1 - q⁻¹ * z) * ((∑ k ∈ Finset.range (2 * n + 1), z ^ k) * (1 - z)) := by ring
        _ = _ := by rw [this]
    · intro α hα
      rw [key, mul_left_comm, Finset.mul_sum, sl2CrystalSum]
      congr 1
      apply Finset.sum_congr rfl
      intro k hk
      have hk' : k < 2 * n + 1 := Finset.mem_range.mp hk
      obtain ⟨m, hm⟩ : ∃ m, 2 * n = k + m := ⟨2 * n - k, by omega⟩
      have h2 : 2 * n - k = m := by omega
      rw [h2, hm, pow_add, ← pow_mul, show 2 * k = k + k by ring, pow_add]
      have h : α ^ k * α⁻¹ ^ k = 1 := by rw [← mul_pow, mul_inv_cancel₀ hα, one_pow]
      linear_combination (α ^ m * α⁻¹ ^ k) * h
