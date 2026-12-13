import OMAStatements.S_mo_443496
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_443496.main := by
  intro R _ _ φ
  have hs : Function.Surjective φ := by
    intro y
    obtain ⟨x, hx⟩ := IsLocalRing.residue_surjective (R := R) (y : IsLocalRing.ResidueField R)
    have hxu : IsUnit x := by
      by_contra hnu
      have h0 : IsLocalRing.residue R x = 0 :=
        (IsLocalRing.residue_eq_zero_iff x).2 ((IsLocalRing.mem_maximalIdeal x).2 hnu)
      rw [hx] at h0; exact y.ne_zero h0
    obtain ⟨u, rfl⟩ := hxu
    exact ⟨u, Units.ext hx⟩
  refine ⟨hs, fun u => ?_, ⟨QuotientGroup.quotientKerEquivOfSurjective φ hs⟩⟩
  rw [MonoidHom.mem_ker, ← IsLocalRing.residue_eq_zero_iff, map_sub, map_one, sub_eq_zero,
    Units.ext_iff]
  rfl
