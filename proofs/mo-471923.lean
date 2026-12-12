-- Upstream: statements/mo-471923.lean (declaration OMA.S_mo_471923.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_471923
import Mathlib

open CategoryTheory CategoryTheory.Limits
open OMA.S_mo_471923

theorem OMA.solution : type_of% @OMA.S_mo_471923.main := by
  intro C _
  refine ⟨fun {X Y} i _ => ⟨by simp, ⟨Fork.IsLimit.mk _ (fun s => s.ι ≫ retraction i) (fun s => ?_) (fun s m hm => ?_)⟩⟩, fun {X Y Z} i f g h ⟨hl⟩ => ⟨Fork.IsLimit.mono hl, fun {A B} e _ u v hev => ?_⟩⟩
  · simpa using s.condition.symm
  · rw [← hm]; simp
  · have hmono : Mono i := Fork.IsLimit.mono hl
    have hv : v ≫ f = v ≫ g := by
      rw [← cancel_epi e]; simp only [← Category.assoc, hev]; simp only [Category.assoc, h]
    obtain ⟨d, hd⟩ := Fork.IsLimit.lift' hl v hv
    change d ≫ i = v at hd
    refine ⟨d, ⟨?_, hd⟩, fun d' ⟨_, h2⟩ => ?_⟩
    · rw [← cancel_mono i, Category.assoc, hd, hev]
    · rw [← cancel_mono i, h2, hd]
