-- Upstream: statements/mo-406336.lean (declaration OMA.S_mo_406336.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_406336
import Mathlib

open OMA.S_mo_406336

theorem OMA.solution : type_of% @OMA.S_mo_406336.main := by
  have happ : ∀ (R : Type) [CommRing R] (l₁ l₂ : List R) (T : R),
      eulerPoly (l₁ ++ l₂) T = eulerPoly l₁ T * eulerPoly l₂ T := by
    intro R _ l₁ l₂ T
    induction l₁ with
    | nil => simp [eulerPoly]
    | cons a as ih => simp only [List.cons_append, eulerPoly, ih]; ring
  have hone : ∀ (R : Type) [CommRing R] (α : List R), twistParams (1 : R) α = α := by
    intro R _ α
    simp [twistParams]
  have hsq : ∀ (R : Type) [CommRing R] (α : List R) (T : R),
      eulerPoly (α.map (fun a => a * a)) (T * T) =
        eulerPoly α T * eulerPoly (twistParams (-1) α) T := by
    intro R _ α T
    induction α with
    | nil => simp [eulerPoly, twistParams]
    | cons a as ih =>
      simp only [List.map_cons, eulerPoly, twistParams] at ih ⊢
      rw [ih]; ring
  have hmapsq : ∀ (R : Type) [CommRing R] (α : List R),
      (twistParams (-1) α).map (fun a => a * a) = α.map (fun a => a * a) := by
    intro R _ α
    simp [twistParams, Function.comp_def]
  have h1 : ∀ (R : Type) [CommRing R] (s : SplitType) (α : List R) (T : R),
      baseChangeEuler s α T = eulerPoly α T * eulerPoly (twistParams (quadSign s) α) T := by
    intro R _ s α T
    cases s with
    | split => simp only [baseChangeEuler, quadSign, hone]
    | inert => simp only [baseChangeEuler, quadSign, hsq]
  refine ⟨h1, ?_, ?_, ?_, ?_⟩
  · intro R _ s α T
    cases s with
    | split => simp only [quadSign, hone]
    | inert => simp only [baseChangeEuler, quadSign, hmapsq]
  · intro R _ β₁ β₂ T
    exact ⟨by rw [automorphicIndEuler, happ], by simp only [automorphicIndEuler, happ]; ring⟩
  · intro R _ β₁ β₂ γ T
    refine ⟨?_, ?_⟩
    · simp only [automorphicIndEuler, neg_mul_neg]
    · rintro rfl
      simp only [automorphicIndEuler, hsq, happ]
  · intro R _ s α T
    rw [h1, happ]
