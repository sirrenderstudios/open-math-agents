-- Upstream: statements/mo-271075.lean (declaration OMA.S_mo_271075.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_271075
import Mathlib

open OMA.S_mo_271075

theorem OMA.solution : type_of% @OMA.S_mo_271075.main := by
  intro k A _ _ _ F hF h1 hmul
  let R : Subalgebra k (Polynomial A) :=
    { carrier := {p | ∀ n, p.coeff n ∈ F n}
      mul_mem' := fun {p q} hp hq n => by
        rw [Polynomial.coeff_mul]
        exact Submodule.sum_mem _ fun x hx => by
          rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hx]
          exact hmul _ _ _ (hp _) _ (hq _)
      add_mem' := fun {p q} hp hq n => by
        rw [Polynomial.coeff_add]
        exact add_mem (hp n) (hq n)
      algebraMap_mem' := fun c n => by
        rw [Polynomial.algebraMap_apply, Polynomial.coeff_C]
        split_ifs with h
        · subst h
          rw [Algebra.algebraMap_eq_smul_one]
          exact Submodule.smul_mem _ c h1
        · exact zero_mem _ }
  refine ⟨R, fun p => Iff.rfl, fun n => ?_, fun n a ha => ⟨Polynomial.monomial n a, fun m => ?_, by simp⟩⟩
  · rw [Polynomial.coeff_X]
    split_ifs with h
    · subst h
      exact hF (Nat.zero_le 1) h1
    · exact zero_mem _
  · rw [Polynomial.coeff_monomial]
    split_ifs with h
    · subst h
      exact ha
    · exact zero_mem _
