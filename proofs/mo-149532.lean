-- Upstream: statements/mo-149532.lean (declaration OMA.S_mo_149532.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_149532
import Mathlib

open OMA.S_mo_149532

theorem OMA.solution : type_of% @OMA.S_mo_149532.main := by
  intro Ω _
  classical
  have wf : WellFounded (WellOrderingRel (α := Ω)) := IsWellFounded.wf
  refine ⟨fun X A => if h : A.Nonempty then (if wf.min A h ∈ X then 1 else 0) else 0, ?_, ?_⟩
  · intro A hA
    refine ⟨fun X => ?_, ?_, ?_, ?_, fun X Y hXY => ?_⟩
    · simp only [dif_pos hA]; split_ifs <;> simp
    · simp [dif_pos hA]
    · simp [dif_pos hA, wf.min_mem]
    · simp [dif_pos hA]
    · simp only [dif_pos hA]
      by_cases hx : wf.min A hA ∈ X
      · have hy : wf.min A hA ∉ Y := fun hy => Set.disjoint_left.1 hXY hx hy
        simp [hx, hy]
      · by_cases hy : wf.min A hA ∈ Y <;> simp [hx, hy]
  · intro A B C hAB hBC hB hC
    simp only [dif_pos hB, dif_pos hC]
    by_cases h : wf.min C hC ∈ B
    · have e : wf.min B hB = wf.min C hC := by
        have h1 := wf.not_lt_min C (hBC (wf.min_mem B hB))
        have h2 := wf.not_lt_min B h
        rcases trichotomous_of (WellOrderingRel (α := Ω)) (wf.min B hB) (wf.min C hC) with h3 | h3 | h3
        · exact absurd h3 h1
        · exact h3
        · exact absurd h3 h2
      simp [h, e]
    · have hA : wf.min C hC ∉ A := fun ha => h (hAB ha)
      simp [h, hA]
