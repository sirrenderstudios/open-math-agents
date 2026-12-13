-- Upstream: statements/mo-245324.lean (declaration OMA.S_mo_245324.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_245324
import Mathlib

open OMA.S_mo_245324

theorem OMA.solution : type_of% @OMA.S_mo_245324.main := by
  intro A _ _ _ _ F hs hF
  dsimp only
  have hF' : ∀ x : A, F * (F * x) = x := fun x => by rw [← mul_assoc, hF, one_mul]
  have hstar : star (1 / 2 : ℂ) = 1 / 2 := by first | simp | rw [star_div₀, star_one, star_ofNat]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun a => ?_⟩ <;>
    (try simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_add, add_mul, mul_sub, sub_mul, one_mul,
      mul_one, mul_assoc, hF, hF', star_smul, star_add, star_sub, star_one, hs, hstar]) <;>
    module
