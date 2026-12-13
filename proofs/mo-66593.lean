-- Upstream: statements/mo-66593.lean (declaration OMA.S_mo_66593.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_66593
import Mathlib

open OMA.S_mo_66593

theorem OMA.solution : type_of% @OMA.S_mo_66593.main := by
  intro α _ I hle hmono hidem
  refine ⟨?_, ?_, ?_⟩
  · ext x
    constructor
    · intro h
      exact ⟨x, h⟩
    · rintro ⟨y, rfl⟩
      exact hidem y
  · intro S hS
    show I (sSup S) = sSup S
    apply le_antisymm (hle _)
    apply sSup_le
    intro s hs
    have hfix : I s = s := hS hs
    calc s = I s := hfix.symm
      _ ≤ I (sSup S) := hmono (le_sSup hs)
  · intro hinf x y hx hy
    constructor
    · apply le_antisymm (hle _)
      apply sup_le
      · calc x = I x := hx.symm
          _ ≤ I (x ⊔ y) := hmono le_sup_left
      · calc y = I y := hy.symm
          _ ≤ I (x ⊔ y) := hmono le_sup_right
    · rw [hinf, hx, hy]
