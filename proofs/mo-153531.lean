-- Upstream: statements/mo-153531.lean (declaration OMA.S_mo_153531.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_153531
import Mathlib

open OMA.S_mo_153531 AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace OMA.H153531

theorem zmod4_cases : ∀ a : ZMod 4, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by decide

theorem prime_mem (p : Ideal (ZMod 4)) (hp : p.IsPrime) (a : ZMod 4) :
    a ∈ p ↔ a = 0 ∨ a = 2 := by
  have h2 : (2 : ZMod 4) ∈ p := by
    refine hp.mem_of_pow_mem 2 ?_
    rw [show (2 : ZMod 4) ^ 2 = 0 by decide]
    exact p.zero_mem
  have h1 : (1 : ZMod 4) ∉ p := (Ideal.ne_top_iff_one p).mp hp.ne_top
  have h3 : (3 : ZMod 4) ∉ p := by
    intro h
    have := p.mul_mem_left 3 h
    rw [show (3 : ZMod 4) * 3 = 1 by decide] at this
    exact h1 this
  rcases zmod4_cases a with rfl | rfl | rfl | rfl
  · simp [p.zero_mem]
  · simp only [h1, false_iff]
    decide
  · simp [h2]
  · simp only [h3, false_iff]
    decide

theorem spec4_sub (x y : PrimeSpectrum (ZMod 4)) : x = y := by
  ext a
  rw [prime_mem _ x.isPrime, prime_mem _ y.isPrime]

end OMA.H153531

open OMA.H153531 in
theorem OMA.solution : type_of% @OMA.S_mo_153531.main := by
  refine ⟨fun X Y f => ?_, ?_⟩
  · unfold ReflectsInitialPullbacks
    simp only [isInitial_iff_isEmpty, Scheme.isEmpty_pullback_iff]
    constructor
    · intro hf Z g hd
      refine ⟨fun z => ?_⟩
      obtain ⟨x, hx⟩ := hf.surj (g z)
      exact Set.disjoint_left.mp hd ⟨x, rfl⟩ ⟨z, hx.symm⟩
    · intro H
      refine ⟨fun y => ?_⟩
      by_contra hy
      have hd : Disjoint (Set.range f) (Set.range (Y.fromSpecResidueField y)) := by
        rw [Scheme.range_fromSpecResidueField, Set.disjoint_singleton_right]
        rintro ⟨x, hx⟩
        exact hy ⟨x, hx⟩
      have hE := H _ _ hd
      have hz : y ∈ Set.range (Y.fromSpecResidueField y) := by
        rw [Scheme.range_fromSpecResidueField]
        rfl
      obtain ⟨z, -⟩ := hz
      exact hE.false z
  · let φ : ZMod 4 →+* ZMod 2 := ZMod.castHom (by norm_num) (ZMod 2)
    have hφ : Function.Surjective φ := ZMod.ringHom_surjective φ
    let f : Spec (CommRingCat.of (ZMod 2)) ⟶ Spec (CommRingCat.of (ZMod 4)) :=
      Spec.map (CommRingCat.ofHom φ)
    let z0 : Spec (CommRingCat.of (ZMod 2)) :=
      (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum (ZMod 2))
    refine ⟨Spec (CommRingCat.of (ZMod 2)), Spec (CommRingCat.of (ZMod 4)), f, inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance, ?_, ?_, ?_⟩
    · exact (IsFinite.SpecMap_iff _).mpr (RingHom.Finite.of_surjective _ hφ)
    · exact ⟨fun x => ⟨z0, spec4_sub _ _⟩⟩
    · intro hepi
      let a : Polynomial ℤ →+* ZMod 4 := Polynomial.eval₂RingHom (Int.castRingHom _) 0
      let b : Polynomial ℤ →+* ZMod 4 := Polynomial.eval₂RingHom (Int.castRingHom _) 2
      have hab : φ.comp a = φ.comp b := by
        refine Polynomial.ringHom_ext (fun n => ?_) ?_
        · simp [a, b]
        · simp only [RingHom.comp_apply, a, b, Polynomial.coe_eval₂RingHom,
            Polynomial.eval₂_X, map_zero]
          decide
      have hc : f ≫ Spec.map (CommRingCat.ofHom a) = f ≫ Spec.map (CommRingCat.ofHom b) := by
        simp only [f, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hab]
      have h1 := Spec.map_injective (hepi.left_cancellation _ _ hc)
      have h2 := congrArg (fun t => t.hom Polynomial.X) h1
      simp [a, b] at h2
      exact absurd h2 (by decide)
