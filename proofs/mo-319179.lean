-- Upstream: statements/mo-319179.lean (declaration OMA.S_mo_319179.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_319179
import Mathlib

open OMA.S_mo_319179

theorem OMA.solution : type_of% @OMA.S_mo_319179.main := by
  intro X R hR A hA
  choose f hf using hR
  let S : ℕ → Set X := fun n => Nat.rec A (fun _ s => s ∪ Set.image2 f s s) n
  have hS : ∀ n, (S n).Countable := by
    intro n
    induction n with
    | zero => exact hA
    | succ n ih => exact ih.union (ih.image2 ih f)
  have hmono : Monotone S := monotone_nat_of_le_succ (fun n => Set.subset_union_left)
  refine ⟨⋃ n, S n, Set.countable_iUnion hS, ?_, ?_⟩
  · intro a ha; exact Set.mem_iUnion.2 ⟨0, ha⟩
  · intro x hx x' hx'
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hx
    obtain ⟨m, hm⟩ := Set.mem_iUnion.1 hx'
    refine ⟨f x x', Set.mem_iUnion.2 ⟨max n m + 1, Or.inr ⟨x, hmono (le_max_left n m) hn, x', hmono (le_max_right n m) hm, rfl⟩⟩, ?_⟩
    exact hf x x'
