import OMAStatements.S_mo_369806
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_369806.main := by
  intro G X _ _ _ _ _ _
  have hf : Continuous (fun p : G × X => (p.1 • p.2, p.2)) := by fun_prop
  have hp : IsProperMap (fun p : G × X => (p.1 • p.2, p.2)) :=
    isProperMap_of_comp_of_t2 (g := Prod.snd) hf continuous_snd
      (show IsProperMap (Prod.snd ∘ fun p : G × X => (p.1 • p.2, p.2)) from
        isProperMap_snd_of_compactSpace)
  exact ⟨hp, fun K hK => hp.isCompact_preimage hK⟩
