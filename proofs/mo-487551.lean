-- Upstream: statements/mo-487551.lean (declaration OMA.S_mo_487551.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_487551
import Mathlib

open OMA.S_mo_487551

theorem OMA.solution : type_of% @OMA.S_mo_487551.main := by
  intro K L _ _ _ _ hd
  have key : ∀ x : L, traceProj K L x
      = algebraMap K L ((Module.finrank K L : K)⁻¹ * Algebra.trace K L x) := fun x => rfl
  have tralg : ∀ c : K, Algebra.trace K L (algebraMap K L c) = (Module.finrank K L : K) * c := by
    intro c
    rw [Algebra.trace_algebraMap]
    simp
  have cancel : ∀ t : K, (Module.finrank K L : K)⁻¹ * ((Module.finrank K L : K) * t) = t := by
    intro t
    rw [← mul_assoc, inv_mul_cancel₀ hd, one_mul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine LinearMap.ext fun x => ?_
    rw [LinearMap.comp_apply, key (traceProj K L x), key x, tralg, cancel]
  · refine le_antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩
      exact ⟨_, (key x).symm⟩
    · rintro _ ⟨c, rfl⟩
      refine ⟨algebraMap K L c, ?_⟩
      rw [key, tralg, cancel]
      rfl
  · ext x
    rw [LinearMap.mem_ker, LinearMap.mem_ker, key, map_eq_zero]
    simp [hd]
  · refine ⟨?_, ?_⟩
    · rw [Submodule.disjoint_def]
      rintro _ ⟨c, rfl⟩ h
      have h' : Algebra.trace K L (algebraMap K L c) = 0 := h
      rw [tralg] at h'
      have : c = 0 := by simpa [hd] using h'
      simp [this]
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      rw [Submodule.mem_sup]
      refine ⟨algebraMap K L ((Module.finrank K L : K)⁻¹ * Algebra.trace K L x), ⟨_, rfl⟩,
        x - algebraMap K L ((Module.finrank K L : K)⁻¹ * Algebra.trace K L x), ?_, by abel⟩
      rw [LinearMap.mem_ker, map_sub, tralg, mul_inv_cancel_left₀ hd, sub_self]
