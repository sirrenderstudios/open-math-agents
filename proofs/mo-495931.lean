import OMAStatements.S_mo_495931
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_495931.main := by
  intro G _ _ _
  refine ⟨⟨fun n hn g => ?_⟩, isClosed_connectedComponent, fun φ hφ hφ' => ?_⟩
  · have hn' : n ∈ connectedComponent (1 : G) := hn
    have hc : Continuous fun x : G => g * x * g⁻¹ := by fun_prop
    have := hc.image_connectedComponent_subset (1 : G) (Set.mem_image_of_mem _ hn')
    have h2 : g * n * g⁻¹ ∈ connectedComponent (1 : G) := by simpa using this
    exact h2
  · apply Set.Subset.antisymm
    · have := hφ.image_connectedComponent_subset (1 : G)
      rwa [map_one] at this
    · intro y hy
      have := hφ'.image_connectedComponent_subset (1 : G) (Set.mem_image_of_mem _ hy)
      rw [map_one] at this
      exact ⟨φ.symm y, this, φ.apply_symm_apply y⟩
