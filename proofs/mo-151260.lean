import OMAStatements.S_mo_151260
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_151260.main := by
  intro G _ h
  push_neg at h
  obtain ⟨x, y, hxy⟩ := h
  refine ⟨Subgroup.zpowers x, ?_, ?_⟩
  · intro hb
    have hx : x = 1 := by
      have : x ∈ Subgroup.zpowers x := Subgroup.mem_zpowers x
      rw [hb, Subgroup.mem_bot] at this; exact this
    apply hxy; rw [hx]; simp
  · intro ht
    have : y ∈ Subgroup.zpowers x := by rw [ht]; exact Subgroup.mem_top y
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 this
    exact hxy ((Commute.refl x).zpow_right k).eq
