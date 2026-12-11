import OMAStatements.S_mo_354580

-- Upstream: statements/mo-354580.lean (declaration OMA.S_mo_354580.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_354580.main := by
  intro V _ _ σ hσ v
  have hs : ∀ w, σ (σ w) = w := fun w => by
    simpa using LinearMap.congr_fun hσ w
  refine ⟨((1/2 : ℂ) • (v + σ v), (1/2 : ℂ) • (v - σ v)), ⟨?_, ?_, ?_⟩, ?_⟩
  · simp [map_add, hs, add_comm]
  · simp [map_sub, hs, smul_sub]
  · rw [← smul_add]; rw [show v + σ v + (v - σ v) = (2 : ℂ) • v by rw [two_smul]; abel]
    rw [smul_smul]; norm_num
  · rintro ⟨a, b⟩ ⟨ha, hb, hv⟩
    have h1 : σ v = a - b := by rw [hv, map_add, ha, hb, sub_eq_add_neg]
    simp only [Prod.mk.injEq]
    rw [h1, hv]
    constructor
    · rw [show a + b + (a - b) = (2:ℂ) • a by rw [two_smul]; abel, smul_smul]; norm_num
    · rw [show a + b - (a - b) = (2:ℂ) • b by rw [two_smul]; abel, smul_smul]; norm_num
