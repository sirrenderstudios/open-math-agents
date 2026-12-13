-- Upstream: statements/mo-105943.lean (declaration OMA.S_mo_105943.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_105943
import Mathlib

open OMA.S_mo_105943

theorem OMA.solution : type_of% @OMA.S_mo_105943.main := by
  intro a b f g c
  have hadd : ∀ (f g : ℝ → ℝ) (s : Set ℝ), eVariationOn (f + g) s ≤ eVariationOn f s + eVariationOn g s := by
    intro f g s
    dsimp only [eVariationOn]
    refine iSup_le ?_
    rintro ⟨n, u, hu, us⟩
    have h1 := eVariationOn.sum_le (f := f) (n := n) hu us
    have h2 := eVariationOn.sum_le (f := g) (n := n) hu us
    calc _ ≤ ∑ i ∈ Finset.range n, (edist (f (u (i+1))) (f (u i)) + edist (g (u (i+1))) (g (u i))) :=
          Finset.sum_le_sum fun i _ => edist_add_add_le _ _ _ _
      _ = _ := Finset.sum_add_distrib
      _ ≤ _ := add_le_add h1 h2
  have hc : BoundedVariationOn (fun _ : ℝ => c) (Set.Icc a b) := by
    unfold BoundedVariationOn
    rw [eVariationOn.constant_on (by rintro _ ⟨x, _, rfl⟩ _ ⟨y, _, rfl⟩; rfl)]
    exact ENNReal.zero_ne_top
  refine ⟨hc, fun hf hg => ⟨?_, ?_, hf.mul hg⟩⟩
  · exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hf, hg⟩) (hadd f g _)
  · have := hc.mul hf
    have e : (fun _ : ℝ => c) * f = c • f := by ext x; simp
    rwa [e] at this
