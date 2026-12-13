import OMAStatements.S_mo_481299
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_481299.main := by
  intro α r s
  constructor
  · intro h
    induction h with
    | intro x _ ih =>
      rintro ⟨X, hx, hX⟩
      obtain ⟨z, hz, hrz⟩ := hX x hx
      exact ih z hrz ⟨X, hz, hX⟩
  · intro h
    by_contra hacc
    refine h ⟨{y | ¬ Acc r y}, hacc, fun y hy => ?_⟩
    by_contra hno
    push_neg at hno
    exact hy (Acc.intro y fun z hz => by
      by_contra hz'
      exact hno z hz' hz)
