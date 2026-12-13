-- Upstream: statements/mo-484670.lean (declaration OMA.S_mo_484670.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_484670
import Mathlib

open OMA.S_mo_484670

theorem OMA.solution : type_of% @OMA.S_mo_484670.main := by
  intro V _ _ G _
  have hq : ∀ x : V → ℝ, dotProduct x ((G.lapMatrix ℝ).mulVec x) =
      (1 / 2 : ℝ) * (∑ u : V, ∑ v : V, if G.Adj u v then (x u - x v) ^ 2 else 0) := by
    intro x
    rw [← Matrix.toLinearMap₂'_apply', SimpleGraph.lapMatrix_toLinearMap₂']
    ring
  refine ⟨(SimpleGraph.isSymm_lapMatrix ℝ G).eq, fun x => ⟨hq x, ?_⟩, by apply SimpleGraph.lapMatrix_mulVec_const_eq_zero, fun x => ?_, fun hc x => ?_⟩
  · rw [hq x]
    apply mul_nonneg (by norm_num)
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by split_ifs <;> positivity
  · rw [SimpleGraph.lapMatrix_mulVec_eq_zero_iff_forall_adj]
  · rw [SimpleGraph.lapMatrix_mulVec_eq_zero_iff_forall_reachable]
    constructor
    · intro h
      obtain ⟨v₀⟩ := hc.nonempty
      exact ⟨x v₀, fun v => h v v₀ (hc.preconnected v v₀)⟩
    · rintro ⟨c, hx⟩ i j _
      rw [hx i, hx j]
