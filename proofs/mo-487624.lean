-- Upstream: statements/mo-487624.lean (declaration OMA.S_mo_487624.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_487624
import Mathlib

open OMA.S_mo_487624

theorem OMA.solution : type_of% @OMA.S_mo_487624.main := by
  have hred : ∀ k, 3 ≤ k → blowupChartX (polyAk k) 2 = polyAk (k - 2) := by
    intro k hk
    funext a b
    simp only [blowupChartX, polyAk]
    split_ifs <;> omega
  refine ⟨?_, ?_, ?_⟩
  · intro f
    simp only [IsSingularAtOrigin, VanishesOrder, dx, dy]
    constructor
    · rintro ⟨h0, h1, h2⟩ i j hij
      rcases (show (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 1) by omega) with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h0
      · simpa using h1
      · simpa using h2
    · intro h
      refine ⟨h 0 0 (by omega), ?_, ?_⟩
      · rw [h 1 0 (by omega)]; simp
      · rw [h 0 1 (by omega)]; simp
  · intro k hk
    refine ⟨⟨?_, 0, 2, rfl, by simp [polyAk]⟩, hred k, ?_⟩
    · intro i j hij
      simp only [polyAk]
      split_ifs <;> omega
    · induction k using Nat.strong_induction_on with
      | _ k ih =>
        rcases (show k = 1 ∨ k = 2 ∨ 3 ≤ k by omega) with rfl | rfl | h3
        · simp [iterBlowupX2, IsSingularAtOrigin, blowupChartX, polyAk]
        · simp [iterBlowupX2, IsSingularAtOrigin, blowupChartX, polyAk, dx]
        · have e : (k + 1) / 2 = ((k - 2) + 1) / 2 + 1 := by omega
          rw [e, iterBlowupX2, hred k h3]
          exact ih (k - 2) (by omega) (by omega)
  · let m3 : Poly2 := fun i j => if i = 3 ∧ j = 0 then 1 else 0
    let e7 : Poly2 := fun i j => if i = 0 ∧ j = 3 then 1 else if i = 5 ∧ j = 0 then 1 else 0
    let e8 : Poly2 := fun i j => if i = 1 ∧ j = 2 then 1 else 0
    let x9 : Poly2 := fun i j => if i = 4 ∧ j = 0 then 1 else 0
    let j10 : Poly2 := fun i j => if i = 0 ∧ j = 3 then 1 else 0
    have hm3 : HasMultiplicity m3 3 := by
      refine ⟨fun i j h => ?_, 3, 0, rfl, by simp [m3]⟩
      simp only [m3]; split_ifs <;> omega
    have hm3b : ¬ IsSingularAtOrigin (blowupChartX m3 3) := by
      simp [IsSingularAtOrigin, blowupChartX, m3]
    refine ⟨m3, m3, e7, e8, x9, j10, hm3, hm3b, hm3, hm3b, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨fun i j h => ?_, 0, 3, rfl, by simp [e7]⟩
      simp only [e7]; split_ifs <;> omega
    · refine ⟨fun i j h => ?_, 2, 0, rfl, by simp [e7, blowupChartX]⟩
      simp only [e7, blowupChartX]; split_ifs <;> omega
    · simp [IsSingularAtOrigin, blowupChartX, e7]
    · refine ⟨fun i j h => ?_, 1, 2, rfl, by simp [e8]⟩
      simp only [e8]; split_ifs <;> omega
    · refine ⟨fun i j h => ?_, 0, 2, rfl, by simp [e8, blowupChartX]⟩
      simp only [e8, blowupChartX]; split_ifs <;> omega
    · simp [IsSingularAtOrigin, blowupChartX, blowupChartY, e8]
    · refine ⟨fun i j h => ?_, 4, 0, rfl, by simp [x9]⟩
      simp only [x9]; split_ifs <;> omega
    · refine ⟨fun i j h => ?_, 0, 3, rfl, by simp [j10]⟩
      simp only [j10]; split_ifs <;> omega
    · refine ⟨fun i j h => ?_, 0, 3, rfl, by simp [j10, blowupChartX]⟩
      simp only [j10, blowupChartX]; split_ifs <;> omega
