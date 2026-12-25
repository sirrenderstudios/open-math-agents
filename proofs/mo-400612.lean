import OMAStatements.S_mo_400612

private lemma no_div_le :
    ∀ n ∈ Finset.Icc 2 25, ∀ m ∈ Finset.Icc 1 n, ¬ ((2 ^ n - 1) ∣ (3 ^ m - 1)) := by
  decide +kernel

theorem OMA.solution : type_of% @OMA.S_mo_400612.main := by
  intro n m hn2 hn25 hm1 hdiv
  by_contra hle
  push Not at hle
  exact no_div_le n (Finset.mem_Icc.mpr ⟨hn2, hn25⟩) m (Finset.mem_Icc.mpr ⟨hm1, hle⟩) hdiv
