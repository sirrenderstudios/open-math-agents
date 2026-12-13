import OMAStatements.S_mo_335036
import Mathlib

open OMA.S_mo_335036

theorem OMA.solution : type_of% @OMA.S_mo_335036.main := by
  intro G _
  have hc : IsClosed (charSet G) := by
    have e : charSet G = {f : G → Circle | f 0 = 1} ∩
        ⋂ x : G, ⋂ y : G, {f : G → Circle | f (x + y) = f x * f y} := by
      ext f
      simp [charSet]
    rw [e]
    refine (isClosed_eq (continuous_apply 0) continuous_const).inter ?_
    refine isClosed_iInter fun x => isClosed_iInter fun y => ?_
    exact isClosed_eq (continuous_apply (x + y)) ((continuous_apply x).mul (continuous_apply y))
  exact ⟨hc, hc.isCompact, isCompact_iff_compactSpace.1 hc.isCompact, inferInstance⟩
