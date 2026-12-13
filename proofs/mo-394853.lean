import OMAStatements.S_mo_394853
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_394853.main := by
  refine ⟨fun p x => by simp only [OMA.S_mo_394853.lorentz]; ring, fun p hp => ?_,
    ⟨Pi.single 0 1, Pi.single 1 1, by simp [OMA.S_mo_394853.lorentz, Pi.single_apply],
      by simp [OMA.S_mo_394853.lorentz, Pi.single_apply]⟩, fun m hm p => ?_⟩
  · have h0 := hp (Pi.single 0 1)
    have h1 := hp (Pi.single 1 1)
    have h2 := hp (Pi.single 2 1)
    have h3 := hp (Pi.single 3 1)
    simp [OMA.S_mo_394853.lorentz, Pi.single_apply] at h0 h1 h2 h3
    funext i
    fin_cases i <;> simp [h0, h1, h2, h3]
  · simp only [OMA.S_mo_394853.massHyperboloidPos, OMA.S_mo_394853.lorentz, Set.mem_setOf_eq]
    have hS : 0 < m ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 := by
      nlinarith [pow_pos hm 2, sq_nonneg (p 1), sq_nonneg (p 2), sq_nonneg (p 3)]
    constructor
    · rintro ⟨h1, h2⟩
      rw [show m ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 = p 0 ^ 2 by nlinarith, Real.sqrt_sq h2.le]
    · intro h
      have hp0 : 0 < p 0 := by rw [h]; exact Real.sqrt_pos.2 hS
      refine ⟨?_, hp0⟩
      have := Real.sq_sqrt hS.le
      rw [← h] at this
      nlinarith
