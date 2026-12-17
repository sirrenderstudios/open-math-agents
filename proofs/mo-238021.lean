-- Upstream: statements/mo-238021.lean (declaration OMA.S_mo_238021.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_238021
import Mathlib

open OMA.S_mo_238021 Matrix
open scoped ComplexConjugate

theorem OMA.solution : type_of% @OMA.S_mo_238021.main := by
  intro n M _ E
  let σ : Equiv.Perm (DoubleIndex n) := Equiv.sumComm (Fin n) (Fin n)
  let s : ℂ := ((Equiv.Perm.sign σ : ℤ) : ℂ)
  have hs : s * s = 1 := by
    simp only [s]
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
    simp
  have key : ∀ A : Matrix (DoubleIndex n) (DoubleIndex n) ℂ, IsDiagonalFrame A →
      A.det ^ 2 = s := by
    intro A ⟨hu, hc⟩
    have h1 : A.map (starRingEnd ℂ) = A.submatrix σ id := by
      ext r j
      rcases r with i | i
      · simp [σ, hc]
      · simp [σ, hc]
    have h2 : starRingEnd ℂ A.det = s * A.det := by
      rw [RingHom.map_det, RingHom.mapMatrix_apply, h1, Matrix.det_permute]
    have h3 : starRingEnd ℂ A.det * A.det = 1 := by
      have := congrArg Matrix.det hu
      rw [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_one] at this
      exact this
    calc A.det ^ 2 = s * (s * A.det) * A.det := by rw [← mul_assoc, hs, one_mul, sq]
      _ = s * (starRingEnd ℂ A.det * A.det) := by rw [← h2]; ring
      _ = s := by rw [h3, mul_one]
  refine ⟨?_, ?_, ?_⟩
  · let c : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
    have hcc : c * c = 1 / 2 := by
      simp only [c]
      rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
      push_cast
      ring
    have hcs : star c = c := Complex.conj_ofReal _
    refine ⟨fromBlocks (c • (1 : Matrix (Fin n) (Fin n) ℂ)) ((c * Complex.I) • 1) (c • 1)
      ((-(c * Complex.I)) • 1), ?_, ?_⟩
    · rw [fromBlocks_conjTranspose, fromBlocks_multiply, ← fromBlocks_one]
      simp only [conjTranspose_smul, conjTranspose_one, smul_mul_smul_comm, mul_one, ← add_smul,
        star_mul', star_neg, hcs]
      have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
      have k1 : ∀ x : ℂ, x = 1 → x • (1 : Matrix (Fin n) (Fin n) ℂ) = 1 := by
        rintro x rfl
        exact one_smul _ _
      have k0 : ∀ x : ℂ, x = 0 → x • (1 : Matrix (Fin n) (Fin n) ℂ) = 0 := by
        rintro x rfl
        exact zero_smul _ _
      congr 1
      · exact k1 _ (by linear_combination 2 * hcc)
      · exact k0 _ (by ring)
      · exact k0 _ (by ring)
      · refine k1 _ ?_
        simp only [Complex.star_def, Complex.conj_I]
        linear_combination 2 * hcc - 2 * c ^ 2 * hI
    · intro i j
      rcases j with k | k <;> by_cases h : i = k <;>
        simp [h, c, Complex.conj_ofReal]
  · intro i j x hx
    rw [doubledTransition, det_fromBlocks_zero₂₁,
      show (E.transition i j x).map (starRingEnd ℂ) =
        (starRingEnd ℂ).mapMatrix (E.transition i j x) from rfl, ← RingHom.map_det]
    have := congrArg Matrix.det (E.unitary_transition i j x hx)
    rw [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_one] at this
    rw [mul_comm]
    exact this
  · rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
    · refine ⟨ContinuousMap.const M 0, fun i x _ A hA => ?_⟩
      rw [key A hA]
      simp [s, h]
    · refine ⟨ContinuousMap.const M Real.pi, fun i x _ A hA => ?_⟩
      rw [key A hA]
      simp [s, h, Circle.coe_exp, Complex.exp_pi_mul_I]
