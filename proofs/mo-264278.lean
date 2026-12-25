import OMAStatements.S_mo_264278

theorem OMA.solution : type_of% @OMA.S_mo_264278.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro G T _ _
    have hcent : Subgroup.center (G × T) = (Subgroup.center G).prod ⊤ := by
      ext ⟨g, t⟩
      simp only [Subgroup.mem_center_iff, Subgroup.mem_prod, Subgroup.mem_top, and_true,
        Prod.ext_iff, Prod.forall, Prod.fst_mul, Prod.snd_mul]
      constructor
      · intro h a
        exact (h a 1).1
      · intro h a b
        exact ⟨h a, mul_comm b t⟩
    let φ : G × T →* G ⧸ Subgroup.center G :=
      (QuotientGroup.mk' (Subgroup.center G)).comp (MonoidHom.fst G T)
    have hsurj : Function.Surjective φ := by
      intro y
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center G) y
      exact ⟨(g, 1), rfl⟩
    have hker : φ.ker = Subgroup.center (G × T) := by
      rw [hcent]
      ext ⟨g, t⟩
      simp [φ, MonoidHom.mem_ker, QuotientGroup.eq_one_iff, Subgroup.mem_prod]
    exact ⟨hcent, ⟨(QuotientGroup.quotientMulEquivOfEq hker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective φ hsurj)⟩⟩
  · intro G₁ G₂ _ _ f hsurj hkerle
    have hmap : (Subgroup.center G₁).map f ≤ Subgroup.center G₂ := by
      rintro y ⟨z, hz, rfl⟩
      rw [Subgroup.mem_center_iff]
      intro g₂
      obtain ⟨g₁, rfl⟩ := hsurj g₂
      rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp hz g₁]
    refine ⟨hmap, fun hbot => ?_⟩
    have hker : f.ker = Subgroup.center G₁ := by
      apply le_antisymm hkerle
      intro z hz
      have hfz : f z ∈ Subgroup.center G₂ := hmap ⟨z, hz, rfl⟩
      rw [hbot, Subgroup.mem_bot] at hfz
      exact hfz
    exact ⟨hker, ⟨(QuotientGroup.quotientMulEquivOfEq hker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective f hsurj)⟩⟩
  · intro G _ z hz g
    rw [(Subgroup.mem_center_iff.mp hz g).symm]
    simp
