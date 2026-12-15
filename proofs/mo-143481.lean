import OMAStatements.S_mo_143481
import Mathlib

open OMA.S_mo_143481

theorem OMA.solution : type_of% @OMA.S_mo_143481.main := by
  have hH : IsHereditary InductiveReals :=
    ⟨fun S hS => hS.1, fun x hx S hS => hS.2 x (hx S hS)⟩
  refine ⟨hH, fun S hS r hr => hr S hS, fun r => ⟨fun hr => ?_, ?_⟩⟩
  · exact hr {r | ∃ n : ℕ, (n : ℝ) = r}
      ⟨⟨0, by simp⟩, fun x ⟨n, hn⟩ => ⟨n + 1, by push_cast; rw [hn]⟩⟩
  · rintro ⟨n, rfl⟩
    induction n with
    | zero => simpa using hH.1
    | succ n ih => push_cast; exact hH.2 _ ih
