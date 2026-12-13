import OMAStatements.S_mo_136381
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_136381.main := by
  intro G _ N H _ hNH
  let φ : H →* MulAut N := (MulAut.conjNormal (H := N)).comp H.subtype
  have hφ : ∀ (h : H) (n : N), ((φ h n : N) : G) = (h : G) * (n : G) * (h : G)⁻¹ := fun h n =>
    MulAut.conjNormal_apply (h : G) n
  have hcompat : ∀ g : H, N.subtype.comp (φ g).toMonoidHom =
      (MulAut.conj (H.subtype g)).toMonoidHom.comp N.subtype := by
    intro g
    ext n
    simp [hφ]
  let F : SemidirectProduct N H φ →* G := SemidirectProduct.lift N.subtype H.subtype hcompat
  have hF : ∀ x : SemidirectProduct N H φ, F x = (x.left : G) * (x.right : G) := fun x => rfl
  have hinj : Function.Injective F := by
    rw [injective_iff_map_eq_one]
    intro x hx
    rw [hF] at hx
    have h1 : (x.left : G) = ((x.right)⁻¹ : H) := by
      rw [Subgroup.coe_inv]
      exact eq_inv_of_mul_eq_one_left hx
    have h2 : (x.left : G) ∈ N ⊓ H := ⟨x.left.2, by rw [h1]; exact (x.right⁻¹).2⟩
    rw [hNH, Subgroup.mem_bot] at h2
    have h3 : (x.right : G) = 1 := by rw [h2, one_mul] at hx; exact hx
    ext
    · simpa using h2
    · simpa using h3
  have hrange : F.range = N ⊔ H := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      rw [hF]
      exact mul_mem (Subgroup.mem_sup_left x.left.2) (Subgroup.mem_sup_right x.right.2)
    · refine sup_le (fun n hn => ⟨⟨⟨n, hn⟩, 1⟩, by rw [hF]; simp⟩)
        (fun h hh => ⟨⟨1, ⟨h, hh⟩⟩, by rw [hF]; simp⟩)
  refine ⟨φ, (MonoidHom.ofInjective hinj).trans (MulEquiv.subgroupCongr hrange), hφ,
    fun n h => rfl⟩
