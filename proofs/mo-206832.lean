-- Upstream: statements/mo-206832.lean (declaration OMA.S_mo_206832.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_206832
import Mathlib

namespace OMA.S_mo_206832

theorem sb (x y : ℝ) (hy : 0 ≤ y) (h : x ≤ y ^ 2) : Real.sqrt x ≤ y :=
  calc Real.sqrt x ≤ Real.sqrt (y ^ 2) := Real.sqrt_le_sqrt h
    _ = y := Real.sqrt_sq hy

theorem m : ∀ ε : ℝ, 0 < ε → ∃ t : ℝ,
    0 < t ∧ t < 1 ∧ 1-t ∈ Set.Ioo (0 : ℝ) 1 ∧ 1+t ∈ Set.Ioo (1 : ℝ) 2 ∧
    euclid (1-t,1-t) (1-t,1+t) + euclid (1-t,1-t) (1+t,1-t) +
      euclid (1-t,1-t) (1+t,1+t) < ε := by
  intro ε hε
  have h0 : 0 < min (1/2 : ℝ) (ε/8) := lt_min (by norm_num) (by positivity)
  have h1 : min (1/2 : ℝ) (ε/8) ≤ 1/2 := min_le_left _ _
  have h2 : min (1/2 : ℝ) (ε/8) ≤ ε/8 := min_le_right _ _
  set t := min (1/2 : ℝ) (ε/8)
  have e1 : euclid (1-t,1-t) (1-t,1+t) ≤ 2*t := sb _ _ (by linarith) (by nlinarith)
  have e2 : euclid (1-t,1-t) (1+t,1-t) ≤ 2*t := sb _ _ (by linarith) (by nlinarith)
  have e3 : euclid (1-t,1-t) (1+t,1+t) ≤ 3*t := sb _ _ (by linarith) (by nlinarith)
  exact ⟨t, h0, by linarith, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith⟩

end OMA.S_mo_206832

open OMA.S_mo_206832 in
theorem OMA.solution : type_of% @OMA.S_mo_206832.main := m
