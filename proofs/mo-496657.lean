import OMAStatements.S_mo_496657
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_496657.main := by
  rintro M _ ⟨m, hm⟩ k
  haveI := hm
  have h : ∀ n : ℤ, Subsingleton (M (m - n)) := fun n =>
    (DirectSum.of_injective (β := fun n : ℤ => M (m - n)) n).subsingleton
  have := h (m - k)
  rwa [sub_sub_cancel] at this
