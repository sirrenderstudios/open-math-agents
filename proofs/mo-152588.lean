import OMAStatements.S_mo_152588

open OMA.S_mo_152588

theorem OMA.solution : type_of% @OMA.S_mo_152588.main := by
  have hc4 : X0_11.c₄ = 496 := by
    norm_num [X0_11, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  have hD : X0_11.Δ = -161051 := by
    norm_num [X0_11, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  refine ⟨hc4, hD, ?_, ?_⟩
  · rw [hc4, hD]; norm_num
  · rw [hc4, hD]
    rintro ⟨n, hn⟩
    have h1 : (161051 : ℚ) * (n : ℚ) = -122023936 := by linarith
    have h2 : (161051 : ℤ) * n = -122023936 := by exact_mod_cast h1
    omega
