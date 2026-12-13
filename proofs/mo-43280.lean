-- Upstream: statements/mo-43280.lean (declaration OMA.S_mo_43280.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_43280
import Mathlib

open OMA.S_mo_43280

theorem OMA.solution : type_of% @OMA.S_mo_43280.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R S M _ _ _ _ ρ ι _ s e h1 h2 h3
    have h4 : ∑ i ∈ s, ρ (e i) = 1 := by rw [← map_sum, h3, map_one]
    refine ⟨?_, ?_, h4, ?_⟩
    · intro i hi
      rw [← map_mul, h1 i hi]
    · intro i hi j hj hij
      rw [← map_mul, h2 i hi j hj hij, map_zero]
    · intro m
      rw [← Finset.sum_smul, h4, one_smul]
  · intro H _ β B hB P hs hd hc i v
    have h1 := congrFun (hc i (Pi.single i v)) (i + 1)
    rw [hB, hs, hd i (i + 1) _ (Nat.succ_ne_self i), Pi.single_eq_same] at h1
    exact h1
  · intro R _ deg h
    refine ⟨?_, ?_⟩
    · rintro ⟨e, he⟩
      obtain ⟨k, hk⟩ := h e
      omega
    · intro x hx
      rw [hx]
      norm_num
  · intro a b p ha hb
    have := Polynomial.sub_dvd_eval_sub a b p
    rwa [ha, hb, sub_zero] at this
  · rintro ⟨p, h2, h4⟩
    have := Polynomial.sub_dvd_eval_sub 2 4 p
    rw [h2, h4] at this
    obtain ⟨k, hk⟩ := this
    omega
  · refine ⟨Polynomial.C (1 / 3) * (Polynomial.X - Polynomial.C 2) * (Polynomial.X - Polynomial.C 4),
      Polynomial.C (-1 / 2) * (Polynomial.X - Polynomial.C 1) * (Polynomial.X - Polynomial.C 4),
      1 - Polynomial.C (1 / 3) * (Polynomial.X - Polynomial.C 2) * (Polynomial.X - Polynomial.C 4)
        - Polynomial.C (-1 / 2) * (Polynomial.X - Polynomial.C 1) * (Polynomial.X - Polynomial.C 4),
      by ring, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp <;> norm_num
