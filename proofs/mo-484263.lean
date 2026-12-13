-- Upstream: statements/mo-484263.lean (declaration OMA.S_mo_484263.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_484263
import Mathlib

open OMA.S_mo_484263

theorem OMA.solution : type_of% @OMA.S_mo_484263.main := by
  intro G _ n
  refine ⟨?_, ?_, ?_⟩
  · intro y
    induction y using QuotientGroup.induction_on with
    | H g =>
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
      exact ⟨g, rfl⟩
  · intro H _ φ hH
    refine ⟨QuotientGroup.lift _ φ ?_, fun g => rfl, fun ψ' h => ?_⟩
    · rintro _ ⟨g, rfl⟩
      rw [MonoidHom.mem_ker, powMonoidHom_apply, map_pow, hH]
    · ext g
      exact h g
  · intro K _ N
    refine ⟨QuotientGroup.map _ _ N ?_, fun g => rfl⟩
    rintro _ ⟨g, rfl⟩
    exact Subgroup.mem_comap.2 ⟨N g, by simp [map_pow]⟩
