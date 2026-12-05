import OMAStatements.S_mo_128285

/-!
The complexified matrix lives in the complex Banach algebra of `d × d` complex matrices with the
L2 operator norm (a complete normed `ℂ`-algebra). Gelfand's spectral radius formula
`spectrum.pow_nnnorm_pow_one_div_tendsto_nhds_spectralRadius` says that `‖A ^ n‖₊ ^ (1 / n)`
tends to the spectral radius of `A` for every element `A` of such an algebra, which is exactly the
claim (nonnegativity of the entries is not needed).
-/

open scoped Matrix.Norms.Operator

theorem OMA.solution : type_of% @OMA.S_mo_128285.main := by
  intro d _ M _
  exact spectrum.pow_nnnorm_pow_one_div_tendsto_nhds_spectralRadius (M.map Complex.ofRealHom)
