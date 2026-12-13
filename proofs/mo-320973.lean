import OMAStatements.S_mo_320973
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_320973.main := by
  refine ⟨fun a => Tropical.add_self a, fun a b h => Tropical.add_eq_zero_iff.1 h, ?_⟩
  rintro S R _ _ hidem ⟨f, hf⟩ x y
  have h0 : ∀ z : S, f z = 0 := fun z => by
    have := congrArg f (hidem z)
    rw [map_add] at this
    simpa using this
  exact hf ((h0 x).trans (h0 y).symm)
