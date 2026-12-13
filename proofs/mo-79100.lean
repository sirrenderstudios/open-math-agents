import OMAStatements.S_mo_79100
import Mathlib

open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_79100.main := by
  intro hloc
  let u : ℂ ⊗[ℝ] ℂ := Complex.I ⊗ₜ[ℝ] Complex.I
  have hu : u * u = 1 := by
    simp [u, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.one_def,
      TensorProduct.neg_tmul, TensorProduct.tmul_neg]
  have h0 : (1 + u) * (1 - u) = 0 := by
    calc (1 + u) * (1 - u) = 1 - u * u := by ring
      _ = 0 := by rw [hu, sub_self]
  let a : ℂ ⊗[ℝ] ℂ := (1 / 2 : ℝ) • (1 + u)
  let b : ℂ ⊗[ℝ] ℂ := (1 / 2 : ℝ) • (1 - u)
  have hab1 : a + b = 1 := by
    simp only [a, b, ← smul_add]
    have : (1 + u) + (1 - u) = (2 : ℝ) • (1 : ℂ ⊗[ℝ] ℂ) := by rw [two_smul]; ring
    rw [this, smul_smul]; norm_num
  have hab : a * b = 0 := by
    simp only [a, b, smul_mul_assoc, mul_smul_comm, h0, smul_zero]
  let φ : ℂ ⊗[ℝ] ℂ →ₐ[ℝ] ℂ :=
    Algebra.TensorProduct.lift (AlgHom.id ℝ ℂ) (Complex.conjAe : ℂ →ₐ[ℝ] ℂ) (fun x y => Commute.all _ _)
  rcases IsLocalRing.isUnit_or_isUnit_of_add_one hab1 with ha | hb
  · have hb0 : b = 0 := (ha.mul_right_eq_zero).1 hab
    have h1 : (1 : ℂ ⊗[ℝ] ℂ) - u = 0 := by
      rcases smul_eq_zero.1 hb0 with h | h
      · norm_num at h
      · exact h
    have h2 := congrArg (Algebra.TensorProduct.lmul' ℝ (S := ℂ)) h1
    simp [u] at h2
  · have ha0 : a = 0 := (hb.mul_left_eq_zero).1 hab
    have h1 : (1 : ℂ ⊗[ℝ] ℂ) + u = 0 := by
      rcases smul_eq_zero.1 ha0 with h | h
      · norm_num at h
      · exact h
    have h2 := congrArg φ h1
    simp [u, φ] at h2
