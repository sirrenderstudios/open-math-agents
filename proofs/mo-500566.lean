-- Upstream: statements/mo-500566.lean (declaration OMA.S_mo_500566.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_500566
import Mathlib

open OMA.S_mo_500566

theorem OMA.solution : type_of% @OMA.S_mo_500566.main := by
  refine ⟨fun α β _ _ _ _ e₁ e₂ => Subsingleton.elim _ _, ?_⟩
  intro ι α β₁ β₂ _ _ _ _ _ _ f e₁ e₂ h1 h2
  refine ⟨{ toEquiv := e₁.symm.trans e₂, map_rel_iff' := ?_ }, fun i => ?_, fun ψ _ => Subsingleton.elim _ _⟩
  · intro a b
    have k1 := h1.le_iff_le (a := a) (b := b)
    have k2 := h2.le_iff_le (a := e₂ (e₁.symm a)) (b := e₂ (e₁.symm b))
    simp only [Function.comp, Equiv.symm_apply_apply] at k1 k2
    simp only [Equiv.trans_apply]
    rw [← k2, k1]
  · show e₂ (e₁.symm (e₁ i)) = e₂ i
    simp
