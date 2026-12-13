import OMAStatements.S_mo_345287
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_345287.main) := by
  intro h
  have e : OMA.S_mo_345287.ccMap (Finsupp.single (1 : ℂˣ) 1) =
      OMA.S_mo_345287.ccMap (Finsupp.single (-1 : ℂˣ) 1) := by
    simp [OMA.S_mo_345287.ccMap]
  have h1 := h e
  rw [Finsupp.single_left_inj (one_ne_zero)] at h1
  have h2 := congrArg (fun u : ℂˣ => (u : ℂ)) h1
  norm_num at h2
