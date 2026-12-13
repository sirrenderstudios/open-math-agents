import OMAStatements.S_mo_385417
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_385417.main) := by
  intro h
  obtain ⟨e⟩ := h ℤ PUnit (Int.castRingHom PUnit)
    (fun p hp => absurd (Subsingleton.elim p ⊤) hp.ne_top)
  have h01 : (0 : ℤ) = 1 := e.injective (Subsingleton.elim _ _)
  exact zero_ne_one h01
