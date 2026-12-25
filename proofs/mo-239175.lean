import OMAStatements.S_mo_239175

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_239175.main := by
  refine ⟨by ring, by ring, by ring, ?_⟩
  intro h
  have h3 := congr_arg (fun p : ℕ[X] => p.coeff 3) h
  simp [coeff_add, coeff_X_pow] at h3
