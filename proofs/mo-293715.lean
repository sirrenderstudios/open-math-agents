-- Upstream: statements/mo-293715.lean (declaration OMA.S_mo_293715.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_293715
import Mathlib

open OMA.S_mo_293715

theorem OMA.solution : type_of% @OMA.S_mo_293715.main := by
  intro M _
  constructor
  · intro hb x
    obtain ⟨⟨a, y⟩, hy⟩ := hb.2 (x, 1)
    simp only [shear, Prod.mk.injEq] at hy
    obtain ⟨rfl, hxy⟩ := hy
    refine ⟨y, hxy, ?_⟩
    have h1 : shear (a, y * a) = shear (a, 1) := by
      simp only [shear, Prod.mk.injEq, true_and]
      rw [← mul_assoc, hxy, one_mul, mul_one]
    have := hb.1 h1
    simp only [Prod.mk.injEq, true_and] at this
    exact this
  · intro h
    refine ⟨fun p q hpq => ?_, fun p => ?_⟩
    · simp only [shear, Prod.mk.injEq] at hpq
      obtain ⟨h1, h2⟩ := hpq
      obtain ⟨y, hy1, hy2⟩ := h p.1
      refine Prod.ext h1 ?_
      calc p.2 = (y * p.1) * p.2 := by rw [hy2, one_mul]
        _ = y * (p.1 * p.2) := mul_assoc _ _ _
        _ = y * (q.1 * q.2) := by rw [h2]
        _ = (y * q.1) * q.2 := (mul_assoc _ _ _).symm
        _ = q.2 := by rw [h1] at hy2; rw [hy2, one_mul]
    · obtain ⟨y, hy1, hy2⟩ := h p.1
      refine ⟨(p.1, y * p.2), ?_⟩
      simp only [shear]
      rw [← mul_assoc, hy1, one_mul]
