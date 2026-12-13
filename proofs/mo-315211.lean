import OMAStatements.S_mo_315211
import Mathlib

open CategoryTheory
theorem OMA.solution : type_of% @OMA.S_mo_315211.main := by
  intro C _ a c X β hβ
  refine ⟨fun k => β c (k, 𝟙 c), fun b f g => ?_, fun u hu => ?_⟩
  · have := hβ b c f g (𝟙 c)
    rw [Category.comp_id] at this
    exact this
  · funext k
    have := hu c k (𝟙 c)
    rw [Category.comp_id] at this
    exact this
