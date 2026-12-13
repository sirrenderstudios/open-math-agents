-- Upstream: statements/mo-293715.lean (declaration OMA.S_mo_293715.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_293715
import Mathlib

open OMA.S_mo_293715

theorem OMA.solution : type_of% @OMA.S_mo_293715.main := by
  intro M _
  constructor
  · rintro ⟨_, hs⟩ x
    have rinv : ∀ z : M, ∃ y, z * y = 1 := fun z => by
      obtain ⟨⟨a, b⟩, h⟩ := hs (z, 1)
      simp only [shear, Prod.mk.injEq] at h
      obtain ⟨rfl, h2⟩ := h
      exact ⟨b, h2⟩
    obtain ⟨y, hy⟩ := rinv x
    obtain ⟨c, hc⟩ := rinv y
    refine ⟨y, hy, ?_⟩
    have hxc : x = c := by
      calc x = x * (y * c) := by rw [hc, mul_one]
        _ = c := by rw [← mul_assoc, hy, one_mul]
    rw [hxc]
    exact hc
  · intro h
    constructor
    · rintro ⟨a, b⟩ ⟨a', b'⟩ heq
      simp only [shear, Prod.mk.injEq] at heq
      obtain ⟨rfl, h2⟩ := heq
      obtain ⟨y, _, hy⟩ := h a
      have hb : b = b' := by
        calc b = y * (a * b) := by rw [← mul_assoc, hy, one_mul]
          _ = y * (a * b') := by rw [h2]
          _ = b' := by rw [← mul_assoc, hy, one_mul]
      rw [hb]
    · rintro ⟨a, c⟩
      obtain ⟨y, hy, _⟩ := h a
      exact ⟨(a, y * c), by simp [shear, ← mul_assoc, hy]⟩
