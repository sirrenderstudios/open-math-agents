import OMAStatements.S_mo_418731
import Mathlib

open Filter

theorem OMA.solution : type_of% @OMA.S_mo_418731.main := by
  intro U hU
  have big : ∀ k : ℕ, {n | k < n} ∈ (U : Filter ℕ) := by
    intro k
    by_contra h
    have h' : ({n | k < n}ᶜ : Set ℕ) ∈ U := Ultrafilter.compl_mem_iff_notMem.2 h
    have hfin : ({n | k < n}ᶜ : Set ℕ).Finite :=
      (Set.finite_le_nat k).subset (fun n (hn : ¬ k < n) => not_lt.1 hn)
    obtain ⟨x, -, hx⟩ := Ultrafilter.eq_pure_of_finite_mem hfin h'
    exact hU x (by rw [hx, Ultrafilter.mem_pure]; rfl)
  have gen : ∀ P : ℕ → Prop, (Set.Infinite {p | P p} ↔
      ∃ x : (U : Filter ℕ).Germ ℕ, (∀ k : ℕ, (k : (U : Filter ℕ).Germ ℕ) < x) ∧ x.LiftPred P) := by
    intro P
    constructor
    · intro hinf
      choose f hf using fun n => hinf.exists_gt n
      refine ⟨(f : (U : Filter ℕ).Germ ℕ), fun k => ?_, ?_⟩
      · rw [show ((k : (U : Filter ℕ).Germ ℕ)) = ((fun _ => k : ℕ → ℕ) : (U : Filter ℕ).Germ ℕ)
          from rfl, Filter.Germ.coe_lt]
        exact Filter.mem_of_superset (big k) (fun n hn => lt_trans hn (hf n).2)
      · rw [Filter.Germ.liftPred_coe]
        exact Filter.Eventually.of_forall (fun n => (hf n).1)
    · rintro ⟨x, hx, hP⟩ hfin
      revert hx hP
      refine Filter.Germ.inductionOn x fun g => ?_
      intro hx hP
      obtain ⟨B, hB⟩ := hfin.bddAbove
      rw [Filter.Germ.liftPred_coe] at hP
      have h1 := hx B
      rw [show ((B : (U : Filter ℕ).Germ ℕ)) = ((fun _ => B : ℕ → ℕ) : (U : Filter ℕ).Germ ℕ)
          from rfl, Filter.Germ.coe_lt] at h1
      obtain ⟨n, hn1, hn2⟩ := (hP.and h1).exists
      exact absurd (hB hn1) (not_le.2 hn2)
  exact ⟨gen _, gen _⟩
