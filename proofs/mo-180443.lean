-- Upstream: statements/mo-180443.lean (declaration OMA.S_mo_180443.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_180443
import Mathlib

open OMA.S_mo_180443

theorem OMA.solution : type_of% @OMA.S_mo_180443.main := by
  intro V U Y _ _ _ _ _ _ N A B C x u w z y hx hy t
  refine ⟨?_, ?_⟩
  · funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [window, transition, injectHead, LinearMap.add_apply, LinearMap.comp_apply,
        Pi.add_apply, LinearMap.pi_apply, Fin.cases_zero, LinearMap.proj_apply, LinearMap.id_apply,
        Fin.val_zero, Nat.sub_zero]
      rw [show t + 1 + N = (t + N) + 1 by omega, hx]
    · simp only [window, transition, injectHead, LinearMap.add_apply, LinearMap.comp_apply,
        Pi.add_apply, LinearMap.pi_apply, Fin.cases_succ, LinearMap.proj_apply,
        LinearMap.zero_apply, add_zero, Fin.val_succ, Fin.coe_castSucc]
      congr 1
      have := j.isLt
      omega
  · simp only [observation, window, LinearMap.comp_apply, LinearMap.proj_apply, Fin.val_last,
      Nat.sub_self, add_zero]
    exact hy t
