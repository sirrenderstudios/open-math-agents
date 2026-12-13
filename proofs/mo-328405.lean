-- Upstream: statements/mo-328405.lean (declaration OMA.S_mo_328405.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_328405
import Mathlib

open OMA.S_mo_328405
open scoped TensorProduct
open UniversalEnvelopingAlgebra

theorem OMA.aux1 (R : Type) [CommRing R] (L : Type) [LieRing L] [LieAlgebra R L]
    (u : UniversalEnvelopingAlgebra R L) :
    u ∈ Algebra.adjoin R (Set.range (ι R : L → UniversalEnvelopingAlgebra R L)) := by
  letI : LieRing (UniversalEnvelopingAlgebra R L) := LieRing.ofAssociativeRing
  let S := Algebra.adjoin R (Set.range (ι R : L → UniversalEnvelopingAlgebra R L))
  letI : LieRing S := LieRing.ofAssociativeRing
  letI : LieAlgebra R S := LieAlgebra.ofAssociativeAlgebra
  let f : L →ₗ⁅R⁆ S :=
    { toFun := fun x => ⟨ι R x, Algebra.subset_adjoin ⟨x, rfl⟩⟩
      map_add' := fun x y => Subtype.ext (by simp)
      map_smul' := fun r x => Subtype.ext (by simp)
      map_lie' := fun {x y} => Subtype.ext (by
        simp [LieRing.of_associative_ring_bracket]) }
  have h : S.val.comp (lift R f) = AlgHom.id R (UniversalEnvelopingAlgebra R L) := by
    apply UniversalEnvelopingAlgebra.hom_ext; apply LieHom.ext; intro x
    show S.val (lift R f (ι R x)) = ι R x
    rw [lift_ι_apply]
    rfl
  have h2 : S.val (lift R f u) = u := AlgHom.congr_fun h u
  rw [← h2]
  exact (lift R f u).2

theorem OMA.aux2 (R : Type) [CommRing R] (L : Type) [LieRing L] [LieAlgebra R L] (x : L) :
    diagCoproduct R L (ι R x) = ι R x ⊗ₜ[R] 1 + 1 ⊗ₜ[R] ι R x := by
  unfold diagCoproduct
  rw [lift_ι_apply]
  rfl

theorem OMA.aux5 (R : Type) [CommRing R] (L : Type) [LieRing L] [LieAlgebra R L] (x : L) :
    counit R L (ι R x) = 0 := by
  unfold counit
  rw [lift_ι_apply]
  rfl

theorem OMA.aux3 {R : Type} [CommRing R] {L : Type} [LieRing L] [LieAlgebra R L]
    {A : Type} [Ring A] [Algebra R A] (φ : UniversalEnvelopingAlgebra R L →ₐ[R] A) (z : A)
    (h : ∀ x : L, φ (ι R x) * z = z * φ (ι R x)) (u : UniversalEnvelopingAlgebra R L) :
    φ u * z = z * φ u := by
  refine Algebra.adjoin_induction (p := fun u _ => φ u * z = z * φ u) ?_ ?_ ?_ ?_
    (OMA.aux1 R L u)
  · rintro _ ⟨x, rfl⟩
    exact h x
  · intro r
    rw [AlgHom.commutes]
    exact Algebra.commutes r z
  · intro a b _ _ ha hb
    rw [map_add, add_mul, mul_add, ha, hb]
  · intro a b _ _ ha hb
    rw [map_mul, mul_assoc, hb, ← mul_assoc, ha, mul_assoc]

theorem OMA.aux6 {R : Type} [CommRing R] {U : Type} [Ring U] [Algebra R U] (c : U)
    (hc : ∀ a : U, a * c = c * a) (t : U ⊗[R] U) :
    t * (c ⊗ₜ[R] 1) = (c ⊗ₜ[R] 1) * t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
      one_mul, hc a]
  | add a b ha hb => rw [add_mul, mul_add, ha, hb]

theorem OMA.aux7 {R : Type} [CommRing R] {U : Type} [Ring U] [Algebra R U] (c : U)
    (hc : ∀ a : U, a * c = c * a) (t : U ⊗[R] U) :
    t * (1 ⊗ₜ[R] c) = (1 ⊗ₜ[R] c) * t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
      one_mul, hc b]
  | add a b ha hb => rw [add_mul, mul_add, ha, hb]

theorem OMA.solution : type_of% @OMA.S_mo_328405.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R _ L _ _
    ext z
    unfold diagCentralizer
    simp only [Subalgebra.mem_centralizer_iff, Set.mem_range, forall_exists_index,
      forall_apply_eq_imp_iff]
    constructor
    · intro h u
      exact OMA.aux3 (diagCoproduct R L) z h u
    · intro h x
      exact h _
  · intro R _ L _ _
    letI : LieRing (UniversalEnvelopingAlgebra R L) := LieRing.ofAssociativeRing
    letI : LieRing (UniversalEnvelopingAlgebra R L ⊗[R] UniversalEnvelopingAlgebra R L) :=
      LieRing.ofAssociativeRing
    have hτ : (Algebra.TensorProduct.comm R (UniversalEnvelopingAlgebra R L)
          (UniversalEnvelopingAlgebra R L)).toAlgHom.comp (diagCoproduct R L) =
        diagCoproduct R L := by
      apply UniversalEnvelopingAlgebra.hom_ext; apply LieHom.ext; intro x
      show (Algebra.TensorProduct.comm R (UniversalEnvelopingAlgebra R L)
          (UniversalEnvelopingAlgebra R L)) (diagCoproduct R L (ι R x)) = diagCoproduct R L (ι R x)
      rw [OMA.aux2, map_add, Algebra.TensorProduct.comm_tmul, Algebra.TensorProduct.comm_tmul,
        add_comm]
    have hτ' : ∀ u, (Algebra.TensorProduct.comm R (UniversalEnvelopingAlgebra R L)
          (UniversalEnvelopingAlgebra R L)) (diagCoproduct R L u) = diagCoproduct R L u :=
      fun u => AlgHom.congr_fun hτ u
    refine ⟨hτ, ?_, ?_, ?_⟩
    · apply UniversalEnvelopingAlgebra.hom_ext; apply LieHom.ext; intro x
      show (Algebra.TensorProduct.lid R (UniversalEnvelopingAlgebra R L))
        ((Algebra.TensorProduct.map (counit R L)
          (AlgHom.id R (UniversalEnvelopingAlgebra R L))) (diagCoproduct R L (ι R x))) = ι R x
      rw [OMA.aux2, map_add, map_add, Algebra.TensorProduct.map_tmul,
        Algebra.TensorProduct.map_tmul, OMA.aux5]
      simp
    · apply UniversalEnvelopingAlgebra.hom_ext; apply LieHom.ext; intro x
      show (Algebra.TensorProduct.rid R R (UniversalEnvelopingAlgebra R L))
        ((Algebra.TensorProduct.map (AlgHom.id R (UniversalEnvelopingAlgebra R L))
          (counit R L)) (diagCoproduct R L (ι R x))) = ι R x
      rw [OMA.aux2, map_add, map_add, Algebra.TensorProduct.map_tmul,
        Algebra.TensorProduct.map_tmul, OMA.aux5]
      simp
    · intro z
      unfold diagCentralizer
      simp only [Subalgebra.mem_centralizer_iff, Set.mem_range, forall_exists_index,
        forall_apply_eq_imp_iff]
      constructor
      · intro h u
        have h1 := h u
        rw [← hτ' u, ← map_mul, ← map_mul, h1]
      · intro h u
        apply (Algebra.TensorProduct.comm R (UniversalEnvelopingAlgebra R L)
          (UniversalEnvelopingAlgebra R L)).injective
        rw [map_mul, map_mul, hτ' u]
        exact h u
  · intro R _ L _ _ c hc
    rw [Subalgebra.mem_center_iff] at hc
    have hL := OMA.aux6 (R := R) c hc
    have hR := OMA.aux7 (R := R) c hc
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [Subalgebra.mem_center_iff]; exact hL
    · rw [Subalgebra.mem_center_iff]; exact hR
    · unfold diagCentralizer
      rw [Subalgebra.mem_centralizer_iff]
      intro g _; exact hL g
    · unfold diagCentralizer
      rw [Subalgebra.mem_centralizer_iff]
      intro g _; exact hR g
    · unfold diagCentralizer
      rw [Subalgebra.mem_centralizer_iff]
      rintro _ ⟨u, rfl⟩
      rw [← map_mul, ← map_mul, hc u]
  · intro R _ L _ _ n e f hyp
    letI : LieRing (UniversalEnvelopingAlgebra R L) := LieRing.ofAssociativeRing
    constructor
    · unfold diagCentralizer
      rw [Subalgebra.mem_centralizer_iff]
      rintro _ ⟨u, rfl⟩
      refine OMA.aux3 (diagCoproduct R L) _ ?_ u
      intro x
      rw [← sub_eq_zero, ← hyp x, OMA.aux2]
      unfold splitCasimir
      rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [LieHom.map_lie, LieHom.map_lie, LieRing.of_associative_ring_bracket,
        LieRing.of_associative_ring_bracket]
      simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
        TensorProduct.sub_tmul, TensorProduct.tmul_sub]
      abel
    · unfold quadraticCasimir splitCasimir
      simp only [map_sum, map_mul, OMA.aux2, Algebra.TensorProduct.includeLeft_apply,
        Algebra.TensorProduct.includeRight_apply]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
      abel
  · intro R _ L _ _ h e f hhe hhf hef hspan
    letI : LieRing (UniversalEnvelopingAlgebra R L) := LieRing.ofAssociativeRing
    have rHE : ι R h * ι R e - ι R e * ι R h = ι R e + ι R e := by
      rw [← LieRing.of_associative_ring_bracket, ← LieHom.map_lie, hhe, map_smul, two_smul]
    have rHF : ι R h * ι R f - ι R f * ι R h = -(ι R f + ι R f) := by
      rw [← LieRing.of_associative_ring_bracket, ← LieHom.map_lie, hhf, map_neg, map_smul,
        two_smul]
    have rEF : ι R e * ι R f - ι R f * ι R e = ι R h := by
      rw [← LieRing.of_associative_ring_bracket, ← LieHom.map_lie, hef]
    have sHE : ι R h * ι R e = ι R e * ι R h + (ι R e + ι R e) := by
      rw [← rHE]; abel
    have sHF : ι R h * ι R f = ι R f * ι R h - (ι R f + ι R f) := by
      rw [sub_eq_iff_eq_add] at rHF; rw [rHF]; abel
    have sEF : ι R e * ι R f = ι R f * ι R e + ι R h := by
      rw [← rEF]; abel
    have cH : diagCoproduct R L (ι R h) * sl2SplitCasimir R L h e f =
        sl2SplitCasimir R L h e f * diagCoproduct R L (ι R h) := by
      rw [OMA.aux2]; unfold sl2SplitCasimir
      simp only [two_smul, add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
        mul_one, sHE, sHF, sEF, TensorProduct.add_tmul, TensorProduct.tmul_add,
        TensorProduct.sub_tmul, TensorProduct.tmul_sub]
      abel
    have cE : diagCoproduct R L (ι R e) * sl2SplitCasimir R L h e f =
        sl2SplitCasimir R L h e f * diagCoproduct R L (ι R e) := by
      rw [OMA.aux2]; unfold sl2SplitCasimir
      simp only [two_smul, add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
        mul_one, sHE, sHF, sEF, TensorProduct.add_tmul, TensorProduct.tmul_add,
        TensorProduct.sub_tmul, TensorProduct.tmul_sub]
      abel
    have cF : diagCoproduct R L (ι R f) * sl2SplitCasimir R L h e f =
        sl2SplitCasimir R L h e f * diagCoproduct R L (ι R f) := by
      rw [OMA.aux2]; unfold sl2SplitCasimir
      simp only [two_smul, add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
        mul_one, sHE, sHF, sEF, TensorProduct.add_tmul, TensorProduct.tmul_add,
        TensorProduct.sub_tmul, TensorProduct.tmul_sub]
      abel
    have zH : ι R h * sl2QuadraticCasimir R L h e f = sl2QuadraticCasimir R L h e f * ι R h := by
      unfold sl2QuadraticCasimir
      simp only [two_smul]
      linear_combination (norm := noncomm_ring) 2 * (rHE * ι R f) + 2 * (ι R e * rHF) +
        2 * (rHF * ι R e) + 2 * (ι R f * rHE)
    have zE : ι R e * sl2QuadraticCasimir R L h e f = sl2QuadraticCasimir R L h e f * ι R e := by
      unfold sl2QuadraticCasimir
      simp only [two_smul]
      linear_combination (norm := noncomm_ring) -(rHE * ι R h) - ι R h * rHE +
        2 * (ι R e * rEF) + 2 * (rEF * ι R e)
    have zF : ι R f * sl2QuadraticCasimir R L h e f = sl2QuadraticCasimir R L h e f * ι R f := by
      unfold sl2QuadraticCasimir
      simp only [two_smul]
      linear_combination (norm := noncomm_ring) -(rHF * ι R h) - ι R h * rHF -
        2 * (rEF * ι R f) - 2 * (ι R f * rEF)
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold diagCentralizer
      rw [Subalgebra.mem_centralizer_iff]
      rintro _ ⟨u, rfl⟩
      refine OMA.aux3 (diagCoproduct R L) _ ?_ u
      intro x
      obtain ⟨a, b, c, rfl⟩ := hspan x
      simp only [map_add, map_smul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, cH, cE, cF]
    · unfold sl2SplitCasimir
      simp only [map_add, map_smul, Algebra.TensorProduct.comm_tmul]
      abel
    · rw [Subalgebra.mem_center_iff]
      intro u
      refine OMA.aux3 (AlgHom.id R _) _ ?_ u
      intro x
      obtain ⟨a, b, c, rfl⟩ := hspan x
      simp only [AlgHom.id_apply, map_add, map_smul, add_mul, mul_add, smul_mul_assoc,
        mul_smul_comm, zH, zE, zF]
    · unfold sl2QuadraticCasimir sl2SplitCasimir
      simp only [two_smul, map_add, map_mul, OMA.aux2, Algebra.TensorProduct.includeLeft_apply,
        Algebra.TensorProduct.includeRight_apply, add_mul, mul_add,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, TensorProduct.add_tmul,
        TensorProduct.tmul_add]
      abel
  · intro R _ L _ _ hab
    letI : LieRing (UniversalEnvelopingAlgebra R L) := LieRing.ofAssociativeRing
    rw [Algebra.eq_top_iff]
    intro z
    unfold diagCentralizer
    rw [Subalgebra.mem_centralizer_iff]
    rintro _ ⟨u, rfl⟩
    refine OMA.aux3 (diagCoproduct R L) _ ?_ u
    intro x
    have hx : ∀ a : UniversalEnvelopingAlgebra R L, a * ι R x = ι R x * a := by
      intro a
      refine OMA.aux3 (AlgHom.id R _) _ ?_ a
      intro y
      have h1 : ι R y * ι R x - ι R x * ι R y = 0 := by
        rw [← LieRing.of_associative_ring_bracket, ← LieHom.map_lie, hab, map_zero]
      exact sub_eq_zero.1 h1
    rw [OMA.aux2, add_mul, mul_add, OMA.aux6 (R := R) _ hx z, OMA.aux7 (R := R) _ hx z]
