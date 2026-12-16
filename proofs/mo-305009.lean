-- Upstream: statements/mo-305009.lean (declaration OMA.S_mo_305009.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_305009
import Mathlib

open OMA.S_mo_305009

theorem OMA.solution : type_of% @OMA.S_mo_305009.main := by
  intro A _
  let S : Submodule ℂ A := Submodule.span ℂ {(1 : A)}
  have hmem : ∀ x : A, x ∈ S ↔ ∃ c : ℂ, c • (1 : A) = x := fun x => Submodule.mem_span_singleton
  let M : NonUnitalStarSubalgebra ℂ A :=
    { carrier := S
      add_mem' := fun {a b} ha hb => S.add_mem ha hb
      zero_mem' := S.zero_mem
      mul_mem' := fun {a b} ha hb => by
        obtain ⟨c, rfl⟩ := (hmem a).1 ha
        obtain ⟨d, rfl⟩ := (hmem b).1 hb
        exact (hmem _).2 ⟨c * d, by rw [← mul_smul_mul_comm, one_mul]⟩
      smul_mem' := fun c {x} hx => S.smul_mem c hx
      star_mem' := fun {a} ha => by
        obtain ⟨c, rfl⟩ := (hmem a).1 ha
        exact (hmem _).2 ⟨star c, by rw [star_smul, star_one]⟩ }
  refine ⟨M, ?_, ?_, pure (1 : A), (Filter.IsApproximateUnit.pure_one (α := A)), ?_⟩
  · exact S.closed_of_finiteDimensional
  · intro x hx y hy
    obtain ⟨c, rfl⟩ := (hmem x).1 hx
    obtain ⟨d, rfl⟩ := (hmem y).1 hy
    rw [mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, smul_comm d c]
  · exact (hmem _).2 ⟨1, one_smul ℂ (1 : A)⟩
