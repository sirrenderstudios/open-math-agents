-- Upstream: statements/mo-365790.lean (declaration OMA.S_mo_365790.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_365790
import Mathlib

open OMA.S_mo_365790 in
theorem OMA.solution : type_of% @OMA.S_mo_365790.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R _ u a b
    have gen : ∀ x : (Matrix (Fin 2) (Fin 2) R)ˣ,
        ((∃ r : R, x = elemUpperUnit r) ∨ (∃ r : R, x = elemLowerUnit r)) →
        x ∈ elementarySubgroup2 R := fun x hx => Subgroup.subset_closure hx
    have dg : ∀ w : Rˣ, diagUnit2 w w⁻¹ ∈ elementarySubgroup2 R := by
      intro w
      have e : diagUnit2 w w⁻¹ = elemUpperUnit (w : R) * elemLowerUnit (-((w⁻¹ : Rˣ) : R)) *
          elemUpperUnit (w : R) * elemUpperUnit (-1) * elemLowerUnit 1 * elemUpperUnit (-1) := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [diagUnit2, elemUpperUnit, elemLowerUnit, Matrix.mul_apply, Fin.sum_univ_two]
      rw [e]
      refine mul_mem (mul_mem (mul_mem (mul_mem (mul_mem ?_ ?_) ?_) ?_) ?_) ?_ <;>
        apply gen <;> simp
    have dm : ∀ p q p' q' : Rˣ, diagUnit2 p q * diagUnit2 p' q' = diagUnit2 (p * p') (q * q') := by
      intro p q p' q'
      ext i j
      fin_cases i <;> fin_cases j <;> simp [diagUnit2, Matrix.mul_apply, Fin.sum_univ_two]
    refine ⟨dg u, ?_⟩
    have e : diagUnit2 (a * b * a⁻¹ * b⁻¹) 1 =
        diagUnit2 a a⁻¹ * diagUnit2 b b⁻¹ * diagUnit2 (b * a)⁻¹ (b * a)⁻¹⁻¹ := by
      rw [dm, dm]
      congr 1 <;> group
    rw [e]
    exact mul_mem (mul_mem (dg a) (dg b)) (dg _)
  · refine ⟨?_, ?_⟩
    · have all : ∀ u : (MonoidAlgebra ℤ Unit)ˣ, u ∈ trivialUnits Unit := by
        intro u
        have hs : ∀ f : MonoidAlgebra ℤ Unit, f = MonoidAlgebra.single () (f.coeff ()) := by
          intro f
          ext
          simp [MonoidAlgebra.coeff_single]
        have h1 : MonoidAlgebra.single () ((u : MonoidAlgebra ℤ Unit).coeff ()) *
            MonoidAlgebra.single () (((u⁻¹ : (MonoidAlgebra ℤ Unit)ˣ) : MonoidAlgebra ℤ Unit).coeff ()) = 1 := by
          rw [← hs, ← hs]
          exact u.mul_inv
        rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.one_def] at h1
        have h2 := congrArg (fun f : MonoidAlgebra ℤ Unit => f.coeff ()) h1
        simp [MonoidAlgebra.coeff_single] at h2
        exact ⟨_, (), Int.eq_one_or_neg_one_of_mul_eq_one h2, hs u.val⟩
      constructor
      intro x y
      induction x using QuotientGroup.induction_on
      induction y using QuotientGroup.induction_on
      exact QuotientGroup.eq.mpr (all _)
    · intro G H _ _ φ
      refine ⟨QuotientGroup.map _ _ (Units.map (MonoidAlgebra.mapDomainRingHom ℤ φ).toMonoidHom) ?_,
        fun u => rfl⟩
      rintro u ⟨s, g, hs, hu⟩
      refine ⟨s, φ g, hs, ?_⟩
      simp [hu, MonoidAlgebra.mapDomainRingHom_apply]
  · let A : Multiplicative (ZMod 5) → MonoidAlgebra ℤ (Multiplicative (ZMod 5)) :=
      fun g => MonoidAlgebra.single g 1
    have hA : ∀ g h, A g * A h = A (g * h) := fun g h => by
      simp [A, MonoidAlgebra.single_mul_single]
    have one : (1 : MonoidAlgebra ℤ (Multiplicative (ZMod 5))) = A 1 := MonoidAlgebra.one_def
    have uv : (A (.ofAdd 1) + A (.ofAdd 4) - 1) * (A (.ofAdd 2) + A (.ofAdd 3) - 1) = 1 := by
      simp only [add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one, hA]
      have e1 : (Multiplicative.ofAdd 1 * Multiplicative.ofAdd 2 : Multiplicative (ZMod 5)) = .ofAdd 3 := by decide
      have e2 : (Multiplicative.ofAdd 1 * Multiplicative.ofAdd 3 : Multiplicative (ZMod 5)) = .ofAdd 4 := by decide
      have e3 : (Multiplicative.ofAdd 4 * Multiplicative.ofAdd 2 : Multiplicative (ZMod 5)) = .ofAdd 1 := by decide
      have e4 : (Multiplicative.ofAdd 4 * Multiplicative.ofAdd 3 : Multiplicative (ZMod 5)) = .ofAdd 2 := by decide
      rw [e1, e2, e3, e4]
      abel
    let U : (MonoidAlgebra ℤ (Multiplicative (ZMod 5)))ˣ :=
      ⟨_, _, uv, by rw [mul_comm]; exact uv⟩
    refine ⟨QuotientGroup.mk U, fun h => ?_⟩
    obtain ⟨s, g, -, hu⟩ := (QuotientGroup.eq_one_iff U).mp h
    have c1 := congrArg (fun f : MonoidAlgebra ℤ (Multiplicative (ZMod 5)) => f.coeff (.ofAdd 1)) hu
    have c4 := congrArg (fun f : MonoidAlgebra ℤ (Multiplicative (ZMod 5)) => f.coeff (.ofAdd 4)) hu
    simp only [U, A] at c1 c4
    rw [MonoidAlgebra.one_def] at c1 c4
    simp [MonoidAlgebra.coeff_single, Finsupp.single_apply] at c1 c4
    have k1 : ((4 : ZMod 5) = 1) ↔ False := by decide
    have k2 : ((1 : ZMod 5) = 4) ↔ False := by decide
    have k3 : ((1 : Multiplicative (ZMod 5)) = .ofAdd 1) ↔ False := by decide
    have k4 : ((1 : Multiplicative (ZMod 5)) = .ofAdd 4) ↔ False := by decide
    simp only [k1, k2, k3, k4, if_false] at c1 c4
    by_cases hg : g = .ofAdd 1
    · subst hg
      have k5 : (Multiplicative.ofAdd (1 : ZMod 5) = .ofAdd 4) ↔ False := by decide
      simp [k5] at c4
    · simp [hg] at c1
  · intro Obj W _ Hom idHom compHom isHomeo push τ hid hpush hτ h0 hinv X' X Y Y' hX f hY hhX hhY
    have key : τ (compHom hY (compHom f hX)) = push hY (τ f) := by
      rw [hτ, hτ, h0 hY hhY, h0 hX hhX]
      simp
    refine ⟨key, ?_⟩
    rw [key]
    obtain ⟨k, hk, -⟩ := hinv hY hhY
    constructor
    · intro e
      have := congrArg (push k) e
      rw [← AddMonoidHom.comp_apply, ← hpush, hk, hid] at this
      simpa using this
    · intro e
      rw [e, map_zero]
