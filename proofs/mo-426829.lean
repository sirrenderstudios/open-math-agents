import OMAStatements.S_mo_426829

theorem OMA.solution : type_of% @OMA.S_mo_426829.main := by
  intro A B f
  constructor
  · intro S T
    exact Set.image_subset_iff
  · intro T S
    constructor
    · intro h b hb a ha
      exact h (by simpa [ha] using hb)
    · intro h a ha
      exact h ha a rfl
