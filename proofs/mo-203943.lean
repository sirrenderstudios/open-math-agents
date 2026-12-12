-- Upstream: statements/mo-203943.lean (declaration OMA.S_mo_203943.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_203943
import Mathlib

open OMA.S_mo_203943

theorem OMA.solution : type_of% @OMA.S_mo_203943.main := by
  intro R _
  refine ⟨fun η hη => ?_, fun z hz => ?_⟩
  · have key : ∀ (M : Type) [AddCommGroup M] [Module R M] (m : M), η M m = (η R 1) • m := by
      intro M _ _ m
      have := hη R M (LinearMap.toSpanSingleton R M m) 1
      simpa using this
    refine ⟨Subring.mem_center_iff.2 fun g => ?_, key⟩
    have h1 := key R g
    have h2 : η R g = g * η R 1 := by
      have := (η R).map_smul g 1
      simpa using this
    rw [← h2, h1, smul_eq_mul]
  · have hz' := Subring.mem_center_iff.1 hz
    refine ⟨fun M _ _ =>
      { toFun := fun m => z • m
        map_add' := fun x y => smul_add z x y
        map_smul' := fun r m => by simp only [RingHom.id_apply, smul_smul, hz' r] },
      fun M N _ _ _ _ f m => ?_, ?_⟩
    · simp
    · simp
