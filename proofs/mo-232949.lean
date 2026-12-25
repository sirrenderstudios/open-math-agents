import OMAStatements.S_mo_232949

theorem OMA.solution : type_of% @OMA.S_mo_232949.main := by
  constructor
  · intro D _ _ a b ha hb hbot
    have hab : a * b ∈ Ideal.span ({a} : Set D) ⊓ Ideal.span ({b} : Set D) := by
      refine ⟨?_, ?_⟩
      · exact Ideal.mul_mem_right b _ (Ideal.subset_span rfl)
      · exact Ideal.mul_mem_left _ a (Ideal.subset_span rfl)
    rw [hbot] at hab
    exact mul_ne_zero ha hb (Ideal.mem_bot.mp hab)
  · intro R _ _
    constructor
    · intro h
      refine ⟨?_, ?_⟩
      · intro hmax
        have hle : (⊤ : Ideal R) ≤ (⊥ : Ideal R) := hmax (bot_le : (⊥ : Ideal R) ≤ ⊤)
        exact one_ne_zero (Ideal.mem_bot.mp (hle (Submodule.mem_top : (1 : R) ∈ (⊤ : Ideal R))))
      · intro I J hIJ
        by_contra hne
        push Not at hne
        rcases hne with ⟨hI, hJ⟩
        have hIa : ∃ a ∈ I, a ≠ 0 := by
          by_contra hall
          push Not at hall
          apply hI
          ext x
          exact ⟨fun hx => Ideal.mem_bot.mpr (hall x hx), fun hx => by rw [Ideal.mem_bot.mp hx]; exact I.zero_mem⟩
        have hJb : ∃ b ∈ J, b ≠ 0 := by
          by_contra hall
          push Not at hall
          apply hJ
          ext x
          exact ⟨fun hx => Ideal.mem_bot.mpr (hall x hx), fun hx => by rw [Ideal.mem_bot.mp hx]; exact J.zero_mem⟩
        rcases hIa with ⟨a, haI, ha0⟩
        rcases hJb with ⟨b, hbJ, hb0⟩
        have hle : Ideal.span ({a} : Set R) ⊓ Ideal.span ({b} : Set R) ≤ I ⊓ J :=
          inf_le_inf (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr haI))
                     (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hbJ))
        rw [hIJ] at hle
        exact h a b ha0 hb0 (le_bot_iff.mp hle)
    · intro hirr a b ha hb hbot
      rcases hirr.2 hbot with hIa | hIb
      · have : a ∈ (⊥ : Ideal R) := by rw [← hIa]; exact Ideal.subset_span rfl
        exact ha (Ideal.mem_bot.mp this)
      · have : b ∈ (⊥ : Ideal R) := by rw [← hIb]; exact Ideal.subset_span rfl
        exact hb (Ideal.mem_bot.mp this)
