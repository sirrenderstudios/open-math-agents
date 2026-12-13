-- Upstream: statements/mo-168841.lean (declaration OMA.S_mo_168841.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_168841
import Mathlib

open OMA.S_mo_168841

theorem OMA.solution : type_of% @OMA.S_mo_168841.main := by
  intro H _
  refine ⟨fun a b => ⟨compl_sup, compl_compl_inf_distrib a b, compl_compl_compl a⟩, by simp,
    fun a b ha hb => ⟨?_, compl_compl_compl a, compl_compl_compl _, le_sup_left.trans le_compl_compl,
      le_sup_right.trans le_compl_compl, fun c hc hac hbc => ?_, ?_, inf_compl_self a⟩, ?_⟩
  · rw [compl_compl_inf_distrib, ha, hb]
  · rw [← hc]; exact compl_le_compl (compl_le_compl (sup_le hac hbc))
  · simp [regSup, compl_sup]
  · intro a b c ha _ _
    calc a ⊓ regSup b c = aᶜᶜ ⊓ (b ⊔ c)ᶜᶜ := by rw [ha]; rfl
      _ = regSup (a ⊓ b) (a ⊓ c) := by rw [← compl_compl_inf_distrib, inf_sup_left]; rfl
