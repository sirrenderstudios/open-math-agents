import OMAStatements.S_mo_268115

-- Problem: when are solutions of the Schrodinger equation radial? (MathOverflow 268115)
-- Counterexample with n = 2: J v = v0 * (x + 1) - v1 * x, S = diag(1, 0), u = (1, 1), t = pi.
-- J u = 1 is radial, but exp(i pi S) u = (-1, 1) and J of it is -2x - 1, not radial.

namespace OMA.P268115

open OMA.S_mo_268115
open scoped ComplexOrder

noncomputable def J : (Fin 2 → ℂ) →ₗ[ℂ] (ℝ → ℂ) where
  toFun v x := v 0 * ((x : ℂ) + 1) - v 1 * x
  map_add' v w := by funext x; simp only [Pi.add_apply]; ring
  map_smul' c v := by funext x; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

theorem J_inj : Function.Injective J := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  have h0 := congrFun hv 0
  have h1 := congrFun hv 1
  simp [J] at h0 h1
  funext i; fin_cases i <;> simp [h0] at h1 ⊢ <;> linear_combination h1

theorem key : NormedSpace.exp (((Real.pi : ℂ) * Complex.I) • Matrix.diagonal ![(1 : ℂ), 0]) =
    Matrix.diagonal ![-1, 1] := by
  rw [← Matrix.diagonal_smul, Matrix.exp_diagonal]
  rw [Pi.exp_def]
  congr 1
  funext i
  fin_cases i <;> simp [← Complex.exp_eq_exp_ℂ, Complex.exp_pi_mul_I]

end OMA.P268115

open OMA.P268115 in
open scoped ComplexOrder in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_268115.main) := by
  intro h
  have hS : (Matrix.diagonal ![(1 : ℂ), 0]).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i; fin_cases i <;> simp
  have hu : OMA.S_mo_268115.Radial (J ![1, 1]) := by
    intro x y _
    simp [J]
  have := h 2 J J_inj _ hS ![1, 1] hu Real.pi 1 (-1) (by norm_num)
  rw [key] at this
  simp [J, Matrix.mulVec_diagonal] at this
  norm_num at this
