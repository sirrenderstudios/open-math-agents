-- Upstream: statements/mo-489237.lean (declaration OMA.S_mo_489237.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_489237
import Mathlib

open OMA.S_mo_489237 AlgebraicGeometry CategoryTheory

namespace OMA.H489237

theorem zmod4_fact : ∀ a : ZMod 4, 2 * a = 0 → ∃ c, a = 2 * c := by decide

theorem zmod4_cases : ∀ a : ZMod 4, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by decide

theorem flat_two {R S : Type} [CommRing R] [CommRing S] [Algebra R S] [Module.Flat R S]
    (hR : ∀ a : R, 2 * a = 0 → ∃ c, a = 2 * c) (hS : (2 : S) = 0) : Subsingleton S := by
  refine subsingleton_of_forall_eq 0 fun b => ?_
  obtain ⟨k, a, y, hx, ha⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero (R := R)
    (M := S) (f := ![2]) (x := ![b]) (by
      rw [Fin.sum_univ_one]
      simp only [Matrix.cons_val_zero]
      rw [Algebra.smul_def, map_ofNat, hS, zero_mul])
  have hb : b = ∑ j, a 0 j • y j := by simpa using hx 0
  rw [hb]
  refine Finset.sum_eq_zero fun j _ => ?_
  have h2 : 2 * a 0 j = 0 := by simpa using ha j
  obtain ⟨c, hc⟩ := hR _ h2
  rw [hc, mul_smul, Algebra.smul_def, map_ofNat, hS, zero_mul]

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

end OMA.H489237

open OMA.H489237 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_489237.main) := by
  intro H
  let φ : ZMod 4 →+* ZMod 2 := ZMod.castHom (by norm_num) (ZMod 2)
  have hφ : Function.Surjective φ := ZMod.ringHom_surjective φ
  let i : Spec (CommRingCat.of (ZMod 2)) ⟶ Spec (CommRingCat.of (ZMod 4)) :=
    Spec.map (CommRingCat.ofHom φ)
  have hi : IsClosedImmersion i := IsClosedImmersion.spec_of_surjective _ hφ
  let z0 : Spec (CommRingCat.of (ZMod 2)) :=
    (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum (ZMod 2))
  obtain ⟨k, V, g, v, het, -, -⟩ := H (Spec (CommRingCat.of (ZMod 4))) 1
    (fun _ => Spec (CommRingCat.of (ZMod 2))) (fun _ => i) (fun _ => hi)
    (fun x => ⟨0, z0, spec4_sub _ _⟩) (i z0)
  obtain ⟨U, hU, hvU, -⟩ :=
    (TopologicalSpace.Opens.isBasis_iff_nbhd.mp V.isBasis_affineOpens) (show v ∈ (⊤ : V.Opens) from trivial)
  have hflat := HasRingHomProperty.appLE @Flat (g ≫ i)
    (inferInstance : Flat (g ≫ i))
    ⟨⊤, isAffineOpen_top _⟩ ⟨U, hU⟩ (by simp)
  let e4 := (Scheme.ΓSpecIso (CommRingCat.of (ZMod 4))).commRingCatIsoToRingEquiv
  let e2 := (Scheme.ΓSpecIso (CommRingCat.of (ZMod 2))).commRingCatIsoToRingEquiv
  have hR : ∀ a : Γ(Spec (CommRingCat.of (ZMod 4)), ⊤), 2 * a = 0 → ∃ c, a = 2 * c := by
    intro a ha
    obtain ⟨c, hc⟩ := zmod4_fact (e4 a) (by rw [← map_ofNat e4 2, ← map_mul, ha, map_zero])
    refine ⟨e4.symm c, e4.injective ?_⟩
    rw [map_mul, map_ofNat, RingEquiv.apply_symm_apply, hc]
  have h20 : (2 : Γ(Spec (CommRingCat.of (ZMod 2)), ⊤)) = 0 :=
    e2.injective (by rw [map_ofNat, map_zero]; decide)
  have hS : (2 : Γ(V, U)) = 0 := by
    rw [← map_ofNat (g.appLE ⊤ U (by simp)).hom 2, h20, map_zero]
  have hsub := @flat_two _ _ _ _ ((g ≫ i).appLE ⊤ U (by simp)).hom.toAlgebra hflat hR hS
  have hnt : Nontrivial Γ(V, U) :=
    RingHom.domain_nontrivial (V.presheaf.germ U v hvU).hom
  exact not_subsingleton _ hsub
