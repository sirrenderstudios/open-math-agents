-- Upstream: statements/mo-306813.lean (declaration OMA.S_mo_306813.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_306813
import Mathlib

open OMA.S_mo_306813

theorem OMA.solution : type_of% @OMA.S_mo_306813.main := by
  intro R A _ _ _ _ _ _
  have h1 : ∀ u : unitary A, star (u : A) * u = 1 := fun u => u.2.1
  have h2 : ∀ u : unitary A, (u : A) * star (u : A) = 1 := fun u => u.2.2
  have ex : ∀ u : unitary A, ∃ e : A ≃⋆ₐ[R] A, (∀ x, e x = (u : A) * x * star (u : A)) ∧
      (∀ x, e.symm x = star (u : A) * x * (u : A)) := by
    intro u
    have e : ∀ y : A, star (u : A) * ((u : A) * y) = y := fun y => by rw [← mul_assoc, h1, one_mul]
    have e' : ∀ y : A, (u : A) * (star (u : A) * y) = y := fun y => by rw [← mul_assoc, h2, one_mul]
    refine ⟨{ toFun := fun x => (u : A) * x * star (u : A), invFun := fun x => star (u : A) * x * (u : A), left_inv := ?_, right_inv := ?_, map_mul' := ?_, map_add' := ?_, map_star' := ?_, map_smul' := ?_ }, fun _ => rfl, fun _ => rfl⟩
    · intro x
      simp [mul_assoc, h1, h2, e, e']
    · intro x
      simp [mul_assoc, h1, h2, e, e']
    · intro x y
      simp [mul_assoc, e]
    · intro x y
      simp [mul_add, add_mul]
    · intro x
      simp [mul_assoc, star_mul]
    · intro r x
      simp [mul_smul_comm, smul_mul_assoc]
  choose Ad hAd hAds using ex
  refine ⟨Ad, hAd, ?_, ?_, ?_, ?_⟩
  · ext x
    rw [hAd]
    simp
  · intro u v x
    rw [hAd, hAd, hAd]
    simp [mul_assoc, star_mul]
  · intro u
    ext x
    rw [hAds, hAd]
    have hi : ((u⁻¹ : unitary A) : A) = star (u : A) := rfl
    rw [hi, star_star]
  · intro u
    constructor
    · intro h
      rw [Subalgebra.mem_center_iff]
      intro b
      have hb : (u : A) * b * star (u : A) = b := by
        rw [← hAd, h]
        rfl
      calc b * (u : A) = ((u : A) * b * star (u : A)) * (u : A) := by rw [hb]
        _ = (u : A) * b := by rw [mul_assoc, h1, mul_one]
    · intro h
      rw [Subalgebra.mem_center_iff] at h
      ext x
      rw [hAd, ← h x, mul_assoc, h2, mul_one]
      rfl
