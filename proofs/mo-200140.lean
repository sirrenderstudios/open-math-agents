import OMAStatements.S_mo_200140
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_200140.main := by
  constructor
  · intro A K _ _ _ _ _ _ B hB hint
    apply hB
    rw [eq_bot_iff]
    intro b hb
    have h1 : IsIntegral A (⟨b, hb⟩ : B) := hint.isIntegral _
    have h2 : IsIntegral A b := h1.map B.val
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 h2
    exact Algebra.mem_bot.2 ⟨y, hy⟩
  · intro A B _ _ _ P hP hmap hff
    haveI := hff
    apply hP
    have h := P.comap_map_eq_self_of_faithfullyFlat (B := B)
    rw [hmap, Ideal.comap_top] at h
    exact h.symm
