-- Upstream: statements/mo-208468.lean (declaration OMA.S_mo_208468.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_208468
import Mathlib

open OMA.S_mo_208468

theorem OMA.solution : type_of% @OMA.S_mo_208468.main := by
  have key : ∀ μ lam : Weight, IsDominantAlgebraic μ →
      IsCohomological μ lam → IsHolomorphicDS lam → lam = Weight.add μ rho := by
    rintro ⟨m1, m2⟩ ⟨l1, l2⟩ ⟨hm1, hm2⟩ ⟨_, ⟨⟨sw, s1, s2⟩, hw⟩⟩ ⟨⟨⟨r1, r2, r3, r4⟩, hgt⟩, hpos⟩
    simp only at hm1 hm2 r1 r2 r3 r4 hgt hpos
    cases sw <;> cases s1 <;> cases s2 <;>
      simp only [WeylC2.act, Weight.add, rho, Weight.mk.injEq] at hw ⊢ <;> omega
  have exist : ∀ μ : Weight, IsDominantAlgebraic μ →
      IsCohomological μ (Weight.add μ rho) ∧ IsHolomorphicDS (Weight.add μ rho) := by
    rintro ⟨m1, m2⟩ ⟨hm1, hm2⟩
    simp only at hm1 hm2
    have hds : IsDiscreteSeriesParam (Weight.add ⟨m1, m2⟩ rho) := by
      simp only [IsDiscreteSeriesParam, IsRegularC2, Weight.add, rho]
      omega
    refine ⟨⟨hds, ⟨false, false, false⟩, ?_⟩, hds, ?_⟩
    · simp [WeylC2.act]
    · simp only [Weight.add, rho]; omega
  have blat : ∀ μ : Weight, blattnerParam (Weight.add μ rho) = ⟨μ.w1 + 3, μ.w2 + 3⟩ := by
    rintro ⟨m1, m2⟩
    simp only [blattnerParam, Weight.add, rho, rhoNMinusRhoC, Weight.mk.injEq]
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro μ hμ
    exact ⟨Weight.add μ rho, exist μ hμ, fun lam' h => key μ lam' hμ h.1 h.2⟩
  · intro μ lam hμ hc hh
    have := key μ lam hμ hc hh
    exact ⟨this, by rw [this, blat]⟩
  · intro lam hc hh
    have h0 : IsDominantAlgebraic ⟨0, 0⟩ := by simp [IsDominantAlgebraic]
    have := key _ lam h0 hc hh
    rw [this, blat]
    simp [Weight.add, rho]
