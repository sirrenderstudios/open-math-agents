import OMAStatements.S_mo_119611

open scoped ArithmeticFunction.sigma

private lemma check_300 : ∀ n ∈ Finset.Icc 1 300,
    (σ 1 (σ 1 n - n) = n ↔ (n = 4 ∨ n = 8 ∨ n = 32 ∨ n = 128)) := by
  decide +kernel

theorem OMA.solution : type_of% @OMA.S_mo_119611.main := by
  intro n h0 h300
  exact check_300 n (Finset.mem_Icc.mpr ⟨h0, h300⟩)
