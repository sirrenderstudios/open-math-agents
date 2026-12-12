-- Upstream: statements/mo-321002.lean (declaration OMA.S_mo_321002.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_321002
import Mathlib

open OMA.S_mo_321002

theorem OMA.solution : type_of% @OMA.S_mo_321002.main := by
  intro K E L _ _ _ _ _ _ _ _ _
  refine ⟨⟨(Units.map (Algebra.norm K : L →* K)).range, fun k => ?_⟩, fun x => ?_⟩
  · simp [MonoidHom.mem_range, Units.ext_iff]
  · refine ⟨Units.mk0 (Algebra.norm E (x : L)) ((Algebra.norm_ne_zero_iff).mpr x.ne_zero), ?_⟩
    simp [Algebra.norm_norm]
