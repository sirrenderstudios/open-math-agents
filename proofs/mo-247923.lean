-- Upstream: statements/mo-247923.lean (declaration OMA.S_mo_247923.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_247923
import Mathlib

open OMA.S_mo_247923

theorem OMA.solution : type_of% @OMA.S_mo_247923.main := by
  intro A _ _ _ _
  constructor
  · intro p hp hsp
    intro f
    have hf : ∀ z w : ℂ, f (z * w) = f z * f w := by
      intro z w
      show 1 + (z * w - 1) • p = (1 + (z - 1) • p) * (1 + (w - 1) • p)
      simp only [mul_add, add_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, hp]
      module
    have h1 : f 1 = 1 := by
      show 1 + ((1 : ℂ) - 1) • p = 1
      simp
    have hstar : ∀ z : ℂ, star (f z) = f (star z) := by
      intro z
      show star (1 + (z - 1) • p) = 1 + (star z - 1) • p
      simp [star_add, star_smul, hsp, star_sub]
    refine ⟨h1, hf, ?_⟩
    intro z hz
    have hz' : z * star z = 1 := by rw [mul_comm]; exact hz
    constructor
    · rw [hstar, ← hf, hz, h1]
    · rw [hstar, ← hf, hz', h1]
  · intro p q _ _ hpq _ z
    simp only [mul_add, add_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, hpq, smul_zero, smul_add]
    abel
