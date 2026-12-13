-- Upstream: statements/mo-177534.lean (declaration OMA.S_mo_177534.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_177534
import Mathlib

open OMA.S_mo_177534

theorem OMA.solution : type_of% @OMA.S_mo_177534.main := by
  intro G k V _ N _ _ _ _ ρ hirr ⟨v, hv0, hv⟩
  let W : Submodule k V :=
    { carrier := {w | ∀ n ∈ N, ρ n w = w}
      add_mem' := fun {a b} ha hb n hn => by rw [map_add, ha n hn, hb n hn]
      zero_mem' := fun n _ => map_zero _
      smul_mem' := fun c w hw n hn => by rw [map_smul, hw n hn] }
  have hinv : ∀ g : G, ∀ w ∈ W, ρ g w ∈ W := by
    intro g w hw n hn
    have hc : g⁻¹ * n * g ∈ N := by
      simpa using (inferInstance : N.Normal).conj_mem n hn g⁻¹
    have := hw _ hc
    calc ρ n (ρ g w) = ρ (n * g) w := by rw [map_mul]; rfl
      _ = ρ (g * (g⁻¹ * n * g)) w := by rw [show n * g = g * (g⁻¹ * n * g) by group]
      _ = ρ g (ρ (g⁻¹ * n * g) w) := by rw [map_mul]; rfl
      _ = ρ g w := by rw [this]
  have hW : W = ⊤ := (hirr W hinv).resolve_left fun h => hv0 (by
    have : v ∈ W := hv
    rw [h] at this
    exact (Submodule.mem_bot k).1 this)
  have hall : ∀ n ∈ N, ∀ w : V, ρ n w = w := fun n hn w => by
    have : w ∈ W := hW ▸ Submodule.mem_top
    exact this n hn
  refine ⟨hall, QuotientGroup.lift N ρ fun n hn => ?_, fun g => rfl⟩
  rw [MonoidHom.mem_ker]
  exact LinearMap.ext (hall n hn)
