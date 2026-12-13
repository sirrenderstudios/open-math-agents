-- Upstream: statements/mo-338656.lean (declaration OMA.S_mo_338656.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_338656
import Mathlib

open OMA.S_mo_338656

theorem OMA.solution : type_of% @OMA.S_mo_338656.main := by
  intro G R _ _ _
  have key : ∀ (g : G) (r : R), Ideal.Quotient.mk (coinvariantIdeal G R) (g • r) =
      Ideal.Quotient.mk (coinvariantIdeal G R) r := by
    intro g r
    rw [Ideal.Quotient.eq]
    have h : r - g • r ∈ coinvariantIdeal G R := Ideal.subset_span ⟨g, r, rfl⟩
    have h' := neg_mem h
    rwa [neg_sub] at h'
  refine ⟨key, ?_⟩
  intro S _ φ
  constructor
  · intro hφ
    have hle : ∀ a ∈ coinvariantIdeal G R, φ a = 0 := by
      intro a ha
      have : coinvariantIdeal G R ≤ RingHom.ker φ := by
        apply Ideal.span_le.mpr
        rintro x ⟨g, r, rfl⟩
        simp [RingHom.mem_ker, map_sub, hφ g r]
      exact this ha
    refine ⟨Ideal.Quotient.lift _ φ hle, ?_, ?_⟩
    · ext x; simp
    · intro ψ hψ
      apply Ideal.Quotient.ringHom_ext
      rw [hψ]; ext x; simp
  · rintro ⟨ψ, hψ, -⟩ g r
    rw [← hψ]; simp [key]
