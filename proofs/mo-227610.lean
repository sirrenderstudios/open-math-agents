import OMAStatements.S_mo_227610
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_227610.main := by
  intro n
  simp only [OMA.S_mo_227610.PermEquiv]
  refine ⟨⟨fun f => ⟨1, fun x => rfl⟩, ?_, ?_⟩, ?_⟩
  · rintro f₁ f₂ ⟨π, hπ⟩
    refine ⟨π⁻¹, fun x => ?_⟩
    rw [hπ (x ∘ ⇑π⁻¹)]
    congr 1
    funext i
    simp
  · rintro f₁ f₂ f₃ ⟨π, hπ⟩ ⟨σ, hσ⟩
    refine ⟨π * σ, fun x => ?_⟩
    rw [hπ x, hσ (x ∘ π)]
    rfl
  · rintro f₁ f₂ ⟨π, hπ⟩
    refine Finset.card_bij (fun x _ => x ∘ π) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [← hπ x]; exact hx
    · intro x _ y _ hxy
      funext i
      have := congrFun hxy (π.symm i)
      simpa using this
    · intro y hy
      refine ⟨y ∘ π.symm, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        rw [hπ]
        have e : (y ∘ ⇑π.symm) ∘ ⇑π = y := by funext i; simp
        rw [e]; exact hy
      · funext i; simp
