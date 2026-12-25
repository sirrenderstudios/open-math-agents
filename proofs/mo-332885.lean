import OMAStatements.S_mo_332885

theorem OMA.solution : type_of% @OMA.S_mo_332885.main := by
  refine ⟨⟨⟨1, 1⟩, rfl, by norm_num [Zsqrtd.norm]⟩, ?_⟩
  intro z h
  have h1 : z.re * z.re - 3 * (z.im * z.im) = -1 := by
    simpa [Zsqrtd.norm, mul_assoc] using h
  have h2 : (z.re * z.re) % 3 = 2 := by omega
  rw [Int.mul_emod] at h2
  have : z.re % 3 = 0 ∨ z.re % 3 = 1 ∨ z.re % 3 = 2 := by omega
  rcases this with hr | hr | hr <;> simp [hr] at h2
