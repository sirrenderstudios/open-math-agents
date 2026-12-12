-- Upstream: statements/mo-339089.lean (declaration OMA.S_mo_339089.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_339089
import Mathlib

open OMA.S_mo_339089

theorem OMA.solution : type_of% @OMA.S_mo_339089.main := by
  intro E _ _
  have hmk : ∀ x y : E, SeparationQuotient.mk x = SeparationQuotient.mk y ↔ ‖x - y‖ = 0 := by
    intro x y
    rw [SeparationQuotient.mk_eq_mk, Metric.inseparable_iff, dist_eq_norm]
  refine ⟨fun x => SeparationQuotient.norm_mk x, fun q => norm_eq_zero, hmk,
    isClosed_eq continuous_norm continuous_const, ?_⟩
  intro F _ _ f C hC hf
  have hf' : ∀ x y, Inseparable x y → f.mkContinuous C hf x = f.mkContinuous C hf y := by
    intro x y h
    rw [Metric.inseparable_iff, dist_eq_norm] at h
    have := hf (x - y)
    rw [h, mul_zero, map_sub] at this
    exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
  refine ⟨(SeparationQuotient.liftCLM (f.mkContinuous C hf) hf').toLinearMap,
    ⟨fun x => rfl, fun q => ?_⟩, ?_⟩
  · obtain ⟨x, rfl⟩ := SeparationQuotient.surjective_mk q
    show ‖f x‖ ≤ C * ‖SeparationQuotient.mk x‖
    rw [SeparationQuotient.norm_mk]
    exact hf x
  · rintro g ⟨hg, _⟩
    ext q
    obtain ⟨x, rfl⟩ := SeparationQuotient.surjective_mk q
    rw [hg]
    rfl
