-- Upstream: statements/mo-35259.lean (declaration OMA.S_mo_35259.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_35259
import Mathlib

open OMA.S_mo_35259

theorem OMA.solution : type_of% @OMA.S_mo_35259.main := by
  intro n w
  have hw : w ∈ permutohedron w := by unfold permutohedron; exact subset_convexHull (𝕜 := ℝ) (s := Set.range fun σ : Equiv.Perm (Fin n) => w ∘ σ) ⟨1, rfl⟩
  refine ⟨⟨w, hw⟩, (by unfold permutohedron; exact Set.Finite.isCompact_convexHull (𝕜 := ℝ) (Set.finite_range fun σ : Equiv.Perm (Fin n) => w ∘ σ)), (by unfold permutohedron; exact convex_convexHull (𝕜 := ℝ) (s := _)), ?_, ?_⟩
  · intro τ x hx
    let g : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) := LinearMap.funLeft ℝ ℝ τ
    have h1 : x ∘ τ ∈ g '' permutohedron w := ⟨x, hx, rfl⟩
    rw [permutohedron, g.image_convexHull] at h1
    refine convexHull_mono ?_ h1
    rintro _ ⟨_, ⟨σ, rfl⟩, rfl⟩
    exact ⟨σ * τ, rfl⟩
  · let f : (Fin n → ℝ) →ₗ[ℝ] ℝ := ∑ i, LinearMap.proj i
    have hf : ∀ x, f x = ∑ i, x i := fun x => by simp [f]
    have hc : Convex ℝ (f ⁻¹' {∑ i, w i}) := (convex_singleton _).linear_preimage f
    have hsub : permutohedron w ⊆ f ⁻¹' {∑ i, w i} :=
      convexHull_min (by rintro _ ⟨σ, rfl⟩; simp [hf, Equiv.sum_comp]) hc
    intro x hx
    simpa [hf] using hsub hx
