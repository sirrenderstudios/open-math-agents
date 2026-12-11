-- Upstream: statements/mo-403814.lean (declaration OMA.S_mo_403814.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_403814
import Mathlib

open OMA.S_mo_403814

theorem OMA.solution : type_of% @OMA.S_mo_403814.main := by
  refine ⟨fun u v => ⟨by simp only [spinorPair]; ring, by simp only [spinorPair]; ring⟩,
    fun μ μh π => ⟨by simp only [spinorPair]; ring, by simp only [spinorPair]; ring⟩,
    fun κ κh μ μh => ⟨by simp only [spacetimeDet, nullVec]; ring,
      by simp only [spacetimeDet, nullVec]; ring, fun h1 h2 => ?_⟩,
    fun κ μ π Φ v w => by
      simp only [omega3, wedge2, wedge3, eval1, thetaPi, alpha0, alpha1, nullVec, nullForm, spinorPair]
      ring,
    fun κ μ μh π Φ v w h => ?_⟩
  · dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first
    | (simp only [eval1, nullForm, nullVec]; ring1)
    | (linear_combination (norm := skip) (spinorPair μ μh) * h1 + h2
       simp only [eval1, nullForm, nullVec, spinorPair]
       ring)
  · linear_combination (norm := skip)
      (-(Φ * spinorPair μ π * wedge2 (thetaPi π) (nullForm 1 κ π) v w)) * h
    simp only [omega3, wedge2, wedge3, eval1, thetaPi, alpha0, alpha1, nullVec, nullForm,
      spinorPair, linSub6]
    ring
