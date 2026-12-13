import OMAStatements.S_mo_258398
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_258398.main) := by
  intro h
  haveI : RegularSpace Prop := (h Prop).2 (fun x U _ _ =>
    ⟨∅, Set.univ, isOpen_empty, isOpen_univ, trivial, by simp, by simp⟩)
  have h1 : (True : Prop) ⤳ False := by
    show nhds (True : Prop) ≤ nhds (False : Prop)
    rw [nhds_false]; exact le_top
  have h2 : (False : Prop) ∈ ({True} : Set Prop) := h1.symm.mem_open isOpen_singleton_true rfl
  simp at h2
