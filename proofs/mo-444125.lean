-- Upstream: statements/mo-444125.lean (declaration OMA.S_mo_444125.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_444125
import Mathlib

namespace OMA.S_mo_444125

theorem sb_main : type_of% @main := by
  refine ⟨?_, ?_⟩
  · intro M K _ _ _ _ P π γ ℓ hP hπ hγt hγ
    have hg : ∀ k r r', dist (π k) (P (γ k (ℓ + r))) ≤
        dist (π k) (P (γ k (ℓ + r'))) + dist r r' := by
      intro k r r'
      have h1 := hP.dist_le_mul (γ k (ℓ + r)) (γ k (ℓ + r'))
      have h2 := (hγ k).dist_le_mul (ℓ + r) (ℓ + r')
      have h3 := dist_triangle (π k) (P (γ k (ℓ + r'))) (P (γ k (ℓ + r)))
      rw [dist_add_left] at h2
      rw [dist_comm (P (γ k (ℓ + r'))) (P (γ k (ℓ + r)))] at h3
      simp only [NNReal.coe_one, one_mul] at h1 h2
      linarith
    have hb : ∀ r, BddAbove (Set.range (fun k : K => dist (π k) (P (γ k (ℓ + r))))) := by
      intro r
      exact (isCompact_range (hπ.dist (hP.continuous.comp (hγt (ℓ + r))))).bddAbove
    apply LipschitzWith.of_le_add
    intro r r'
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨k, rfl⟩
    have hk := le_csSup (hb r') ⟨k, rfl⟩
    have := hg k r r'
    simp only at hk
    linarith
  · intro Q h0 hcl hext t ht
    by_contra hQt
    set A : Set ℝ := {l | 0 ≤ l ∧ ∀ s, 0 ≤ s → s ≤ l → Q s} with hAdef
    have hA0 : (0 : ℝ) ∈ A := ⟨le_rfl, fun s hs hs' => by rwa [le_antisymm hs' hs]⟩
    have hbdd : BddAbove A := ⟨t, fun l hl => le_of_not_gt fun h => hQt (hl.2 t ht h.le)⟩
    set L := sSup A with hLdef
    have hL0 : 0 ≤ L := le_csSup hbdd hA0
    have hbelow : ∀ s, 0 ≤ s → s < L → Q s := by
      intro s hs hsL
      obtain ⟨a, ha, hsa⟩ := exists_lt_of_lt_csSup ⟨0, hA0⟩ hsL
      exact ha.2 s hs hsa.le
    have hQL : Q L := by
      rcases hL0.eq_or_lt with h | hL
      · rw [← h]; exact h0
      have hmem : L ∈ closure {t : ℝ | 0 ≤ t ∧ Q t} := by
        rw [Metric.mem_closure_iff]
        intro ε hε
        refine ⟨max 0 (L - ε / 2), ⟨le_max_left _ _,
          hbelow _ (le_max_left _ _) (max_lt hL (by linarith))⟩, ?_⟩
        have h1 : max 0 (L - ε / 2) ≤ L := max_le hL0 (by linarith)
        have h2 : L - ε / 2 ≤ max 0 (L - ε / 2) := le_max_right _ _
        rw [Real.dist_eq, abs_of_nonneg (by linarith)]
        linarith
      rw [hcl.closure_eq] at hmem
      exact hmem.2
    have hLA : ∀ s, 0 ≤ s → s ≤ L → Q s := fun s hs hsL =>
      (lt_or_eq_of_le hsL).elim (hbelow s hs) (fun h => h ▸ hQL)
    obtain ⟨ε, hε, hall⟩ := hext L hL0 hLA
    have hmem : L + ε ∈ A := ⟨by linarith, fun s hs h => hall s hs h⟩
    have := le_csSup hbdd hmem
    linarith

end OMA.S_mo_444125

theorem OMA.solution : type_of% @OMA.S_mo_444125.main := OMA.S_mo_444125.sb_main
