import OMAStatements.S_mo_133715
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_133715.main := by
  rintro X _ _ A F x hF hA ⟨f, hfA, hfx, hf⟩
  by_contra hx
  have h1 := hA f hfA x
  rw [hfx, norm_one] at h1
  rcases F.eq_empty_or_nonempty with rfl | hne
  · rw [Set.image_empty, Real.sSup_empty] at h1
    linarith
  · have hc : IsCompact ((fun w => ‖f w‖) '' F) := hF.isCompact.image f.continuous.norm
    obtain ⟨y, hy, hye⟩ := hc.sSup_mem (hne.image _)
    have h2 : ‖f y‖ = sSup ((fun w => ‖f w‖) '' F) := hye
    rw [← h2] at h1
    have hyx : y ≠ x := fun h => hx (h ▸ hy)
    linarith [hf y hyx]
