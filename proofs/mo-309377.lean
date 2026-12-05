import OMAStatements.S_mo_309377

/-!
For a surface with Gaussian curvature `K`, the curvature operator in an orthonormal frame is
`K * (x i * y j - y i * x j)`, an antisymmetric 2x2 matrix whose determinant is
`K^2 * (x 0 * y 1 - x 1 * y 0)^2`. This is quadratic in each argument, not bilinear.
If a bilinear `D` agreed with it, then with `e0 = Pi.single 0 1`, `e1 = Pi.single 1 1`,
`D (2 • e0) e1 = 2 * D e0 e1` would give `4 K^2 = 2 K^2`, forcing `K = 0`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_309377.main := by
  intro K hK ⟨D, _, hD⟩
  have h1 := hD (Pi.single 0 1) (Pi.single 1 1)
  have h2 := hD ((2 : ℝ) • Pi.single 0 1) (Pi.single 1 1)
  rw [map_smul, LinearMap.smul_apply, h1] at h2
  simp [OMA.S_mo_309377.surfaceCurvature, Matrix.det_fin_two] at h2
  have : K ^ 2 = 0 := by nlinarith
  exact hK (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this)
