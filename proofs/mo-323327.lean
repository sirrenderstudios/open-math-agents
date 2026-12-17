-- Upstream: statements/mo-323327.lean (declaration OMA.S_mo_323327.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_323327
import Mathlib

open OMA.S_mo_323327

theorem OMA.solution : type_of% @OMA.S_mo_323327.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro T
    constructor
    · intro h
      refine ⟨T 1, fun v => ?_⟩
      have := h v 1
      simp only [act, mul_one] at this
      rw [this]; exact mul_comm _ _
    · rintro ⟨b, hb⟩ a v
      simp only [act, hb]
      ring
  · intro z
    constructor
    · intro _
      exact ⟨z, rfl⟩
    · intro _ a
      simp [mul_comm]
  · intro z
    constructor
    · intro h
      obtain ⟨_, h2⟩ := h (1, 0)
      have h3 := congrArg Prod.fst h2
      simp at h3
      refine ⟨z.1, ?_⟩
      ext
      · simp
      · simp
        linear_combination -h3
    · rintro ⟨c, rfl⟩ a
      constructor
      · exact mul_comm _ _
      · simp
  · intro D _ _ L R hinj hcomm ⟨P, hPP, hP⟩
    have hsurj : ∀ t : D, ∃ b, L b = t := by
      intro t
      apply hcomm
      intro c
      rw [← mul_one (R c), ← map_one R, show (c : ℂ) = c • (1 : ℂ) by simp, map_smul]
      simp [Algebra.smul_def]
      rw [Algebra.commutes]
    have hcomm' : ∀ a b : D, a * b = b * a := by
      intro a b
      obtain ⟨a', rfl⟩ := hsurj a
      obtain ⟨b', rfl⟩ := hsurj b
      rw [← map_mul, ← map_mul, mul_comm]
    have key : ∀ a, L a = L a.swap := by
      intro a
      have h := hP a
      rw [hcomm' (L a.swap) P] at h
      calc L a = P * P * L a := by rw [hPP, one_mul]
        _ = P * (P * L a) := by rw [mul_assoc]
        _ = P * (P * L a.swap) := by rw [h]
        _ = L a.swap := by rw [← mul_assoc, hPP, one_mul]
    have := hinj (key (1, 0))
    simp [Prod.swap] at this
