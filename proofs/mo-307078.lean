-- Upstream: statements/mo-307078.lean (declaration OMA.S_mo_307078.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_307078
import Mathlib

open OMA.S_mo_307078

open Polynomial in
theorem OMA307078.pos (Q : ℝ[X]) (hQ : Odd Q.natDegree) (hc : 0 < Q.leadingCoeff) :
    ∃ x, Q.eval x = 0 := by
  have hdeg : 0 < Q.natDegree := hQ.pos
  have hd1 : 0 < Q.degree := natDegree_pos_iff_degree_pos.mp hdeg
  have h1 := Polynomial.tendsto_atTop_of_leadingCoeff_nonneg Q hd1 hc.le
  have hnX : (-X : ℝ[X]).natDegree ≠ 0 := by simp
  have hlc : (Q.comp (-X)).leadingCoeff = - Q.leadingCoeff := by
    rw [Polynomial.leadingCoeff_comp hnX]
    simp [hQ.neg_one_pow]
  have hdc : 0 < (Q.comp (-X)).degree := by
    apply natDegree_pos_iff_degree_pos.mp
    rw [Polynomial.natDegree_comp]
    simpa using hdeg
  have h2 := Polynomial.tendsto_atBot_of_leadingCoeff_nonpos (Q.comp (-X)) hdc (by rw [hlc]; linarith)
  obtain ⟨x1, hx1⟩ := (h1.eventually_gt_atTop 0).exists
  obtain ⟨x2, hx2⟩ := (h2.eventually_lt_atBot 0).exists
  simp at hx2
  have hmem : (0 : ℝ) ∈ Set.uIcc (Q.eval (-x2)) (Q.eval x1) := by
    rw [Set.mem_uIcc]; left; exact ⟨hx2.le, hx1.le⟩
  obtain ⟨x, _, hx⟩ := intermediate_value_uIcc (a := -x2) (b := x1) Q.continuous.continuousOn hmem
  exact ⟨x, hx⟩

theorem OMA.solution : type_of% @OMA.S_mo_307078.main := by
  refine ⟨?_, ?_⟩
  · intro P hP
    have hdeg : 0 < P.natDegree := hP.pos
    have hP0 : P ≠ 0 := fun h => by simp [h] at hdeg
    have hc : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP0
    rcases lt_or_gt_of_ne hc with hneg | hpos
    · obtain ⟨x, hx⟩ := OMA307078.pos (-P) (by simpa using hP) (by simpa using hneg)
      exact ⟨x, by simpa using hx⟩
    · exact OMA307078.pos P hP hpos
  · intro R _ _ _ P hP ⟨x, hx⟩
    have hmem : x ∈ P.roots.toFinset := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP]; exact hx
    have hne : P.roots.toFinset.Nonempty := ⟨x, hmem⟩
    have hroot : ∀ y : R, y ∈ P.roots.toFinset ↔ P.eval y = 0 := by
      intro y
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP]; rfl
    refine ⟨P.roots.toFinset.min' hne, ⟨(hroot _).mp (Finset.min'_mem _ hne), ?_⟩, ?_⟩
    · intro y hy
      exact Finset.min'_le _ _ ((hroot y).mpr hy)
    · rintro s ⟨hs, hs'⟩
      exact le_antisymm (hs' _ ((hroot _).mp (Finset.min'_mem _ hne)))
        (Finset.min'_le _ _ ((hroot s).mpr hs))
