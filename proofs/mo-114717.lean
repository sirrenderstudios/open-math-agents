import OMAStatements.S_mo_114717
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_114717.main := by
  intro E F _ _ _ _ _ h hs
  have hc : IsCompl (LinearMap.ker h) (LinearMap.ker h)ᗮ :=
    Submodule.isCompl_orthogonal _
  have bij : Function.Bijective (h.domRestrict (LinearMap.ker h)ᗮ) := by
    constructor
    · rintro ⟨x, hx⟩ ⟨y, hy⟩ e
      simp only [LinearMap.domRestrict_apply] at e
      have h1 : x - y ∈ LinearMap.ker h := by simp [LinearMap.mem_ker, e]
      have h2 : x - y ∈ (LinearMap.ker h)ᗮ := Submodule.sub_mem _ hx hy
      have h3 : x - y ∈ LinearMap.ker h ⊓ (LinearMap.ker h)ᗮ := ⟨h1, h2⟩
      rw [hc.inf_eq_bot, Submodule.mem_bot, sub_eq_zero] at h3
      exact Subtype.ext h3
    · intro y
      obtain ⟨x, rfl⟩ := hs y
      have hx : x ∈ LinearMap.ker h ⊔ (LinearMap.ker h)ᗮ := by
        rw [hc.sup_eq_top]; exact Submodule.mem_top
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
      refine ⟨⟨b, hb⟩, ?_⟩
      simp [LinearMap.mem_ker.1 ha]
  refine ⟨hc, bij, ?_⟩
  let e := LinearEquiv.ofBijective (h.domRestrict (LinearMap.ker h)ᗮ) bij
  refine ⟨(LinearMap.ker h)ᗮ.subtype ∘ₗ e.symm.toLinearMap, ?_, ?_⟩
  · ext y
    have := e.apply_symm_apply y
    exact this
  · rw [LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range e.symm), Submodule.range_subtype]
