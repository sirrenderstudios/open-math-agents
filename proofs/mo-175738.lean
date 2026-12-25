import OMAStatements.S_mo_175738

theorem OMA.solution : type_of% @OMA.S_mo_175738.main := by
  intro f
  have h2 : f (2, 0) = (2 : ℕ) • f (1, 0) := by
    rw [← map_nsmul]
    congr 1
  have hne : f (2, 0) ≠ (0, 0) := by
    intro h
    have h0 : f (2, 0) = f 0 := by rw [map_zero]; exact h
    have h1 : ((2 : ZMod 4), (0 : ZMod 2)) = (0, 0) := f.injective h0
    have h2' : (2 : ZMod 4) = 0 := congrArg Prod.fst h1
    revert h2'; decide
  rcases h : f (1, 0) with ⟨a, b⟩
  rw [h2, h] at hne ⊢
  fin_cases a <;> fin_cases b <;> first | exact False.elim (hne rfl) | rfl
