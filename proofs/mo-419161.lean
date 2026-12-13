import OMAStatements.S_mo_419161
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_419161.main := by
  intro k G V _ _ _ _ _ _ _ _ _ hirr z hz
  have hzc : ∀ g : G, z * g = g * z := fun g => (Set.mem_center_iff.1 hz).comm g
  let T : V →ₗ[k] V := { toFun := fun v => z • v, map_add' := smul_add z, map_smul' := fun c v => by rw [RingHom.id_apply]; exact (smul_comm c z v).symm }
  have hT : ∀ v, T v = z • v := fun v => rfl
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue T
  have hinv : ∀ (g : G) (w : Module.End.eigenspace T c), g • (w : V) ∈ Module.End.eigenspace T c := by
    intro g w
    have hw := Module.End.mem_eigenspace_iff.1 w.2
    rw [hT] at hw
    rw [Module.End.mem_eigenspace_iff, hT, ← mul_smul, hzc g, mul_smul, hw, smul_comm c g]
  have hall : ∀ v : V, z • v = c • v := by
    intro v
    rcases hirr _ hinv with h | h
    · obtain ⟨x, hx⟩ := hc.exists_hasEigenvector
      have hx1 : x ∈ Module.End.eigenspace T c := hx.1
      rw [h] at hx1
      exact absurd ((Submodule.mem_bot k).1 hx1) hx.2
    · have hv : v ∈ Module.End.eigenspace T c := by rw [h]; exact Submodule.mem_top
      exact Module.End.mem_eigenspace_iff.1 hv
  refine ⟨c, ?_, hall, fun v => ?_⟩
  · intro hc0
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    have h1 := hall v
    rw [hc0, zero_smul] at h1
    exact hv ((smul_eq_zero_iff_eq z).1 h1)
  · rw [hall v]
    exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self v)
