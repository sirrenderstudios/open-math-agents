import OMAStatements.S_mo_499248
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_499248.main) := by
  intro h
  have key : ∀ x : OMA.S_mo_499248.GlobalSectionsO_neg1 ℚ, x.1 = (0, 0) := by
    rintro ⟨⟨p, q⟩, hpq⟩
    have hp : p = 0 := by
      ext n
      have := hpq (n : ℤ)
      simp only [Int.natCast_nonneg, if_true, Int.toNat_natCast] at this
      rw [this, if_neg (by omega)]
      simp
    have hq : q = 0 := by
      ext n
      have := hpq (-1 - (n : ℤ))
      rw [if_neg (by omega), if_pos (by omega)] at this
      have e : (-1 - (-1 - (n : ℤ))).toNat = n := by
        have : (-1 - (-1 - (n : ℤ))) = (n : ℤ) := by ring
        rw [this, Int.toNat_natCast]
      rw [e] at this
      simp [← this]
    simp [hp, hq]
  obtain ⟨x, y, hxy⟩ := h ℚ inferInstance
  exact hxy (Subtype.ext ((key x).trans (key y).symm))
