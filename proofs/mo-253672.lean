-- Upstream: statements/mo-253672.lean (declaration OMA.S_mo_253672.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_253672
import Mathlib

open OMA.S_mo_253672

theorem OMA.solution : type_of% @OMA.S_mo_253672.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n
    have h := ArithmeticFunction.coe_mul_zeta_apply (f := (ArithmeticFunction.moebius : ArithmeticFunction ℤ)) (x := n)
    rw [← h, ArithmeticFunction.moebius_mul_coe_zeta, ArithmeticFunction.one_apply]
  · intro m n h
    exact ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime h
  · intro f g hfg n hn
    have := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (f := f) (g := g)).mp hfg n hn
    rw [← this, ← Nat.sum_divisorsAntidiagonal (fun a b => (ArithmeticFunction.moebius a : ℤ) * g b)]
    simp
