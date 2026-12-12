-- Upstream: statements/mo-371827.lean (declaration OMA.S_mo_371827.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_371827
import Mathlib

open OMA.S_mo_371827
open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_371827.main := by
  intro X A hA r s hrs f hf
  obtain ⟨φ, g, hφ, hg⟩ := hA f hf
  refine ⟨Set.range (fun m => φ (2 * m)), ?_⟩
  rintro ⟨x, h1, h2⟩
  have he : ∀ m, f (φ (2 * m)) x ≤ r := fun m => h1 _ ⟨m, rfl⟩
  have ho : ∀ m, s ≤ f (φ (2 * m + 1)) x := fun m => h2 _ (by
    rintro ⟨k, hk⟩
    have := hφ.injective hk
    omega)
  have m1 : StrictMono (fun m : ℕ => 2 * m) := fun a b h => by simp only; omega
  have m2 : StrictMono (fun m : ℕ => 2 * m + 1) := fun a b h => by simp only; omega
  have te : Tendsto (fun m => f (φ (2 * m)) x) atTop (𝓝 (g x)) := (hg x).comp m1.tendsto_atTop
  have tO : Tendsto (fun m => f (φ (2 * m + 1)) x) atTop (𝓝 (g x)) :=
    (hg x).comp m2.tendsto_atTop
  have a := le_of_tendsto' te he
  have b := ge_of_tendsto' tO ho
  linarith
