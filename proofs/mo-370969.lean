-- Upstream: statements/mo-370969.lean (declaration OMA.S_mo_370969.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_370969
import Mathlib

namespace OMA.P370969

open Matrix

theorem lin {L : Type*} [Field L] {n : ℕ} (A : Matrix (Fin n) (Fin n) L) (c : Fin n → L) :
    (∃! y, A *ᵥ y = c) ↔ A.det ≠ 0 := by
  constructor
  · rintro ⟨y, hy, hu⟩ hdet
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
    have h := hu (y + v) (by show A *ᵥ (y + v) = c; rw [Matrix.mulVec_add, hv, add_zero, hy])
    exact hv0 (by simpa using h)
  · intro hdet
    have hu : IsUnit A.det := isUnit_iff_ne_zero.2 hdet
    refine ⟨A⁻¹ *ᵥ c, ?_, ?_⟩
    · simp only
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
    · intro y hy
      rw [← hy, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]

theorem main_proof : type_of% @OMA.S_mo_370969.main := by
  intro p _ K _ _ L _ _ hcl n a b
  haveI : IsAlgClosed L := hcl.isAlgClosed
  haveI : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  haveI : ExpChar L p := ExpChar.prime Fact.out
  have hp : 0 < p := (Fact.out : p.Prime).pos
  let M : Matrix (Fin n) (Fin n) K := Matrix.of fun i j : Fin n => a i j ^ p ^ (n - 1 - (i : ℕ))
  let M' : Matrix (Fin n) (Fin n) L := (algebraMap K L).mapMatrix M
  let c : Fin n → L := fun i => algebraMap K L (b i) ^ p ^ (n - 1 - (i : ℕ))
  let φ : (Fin n → L) → (Fin n → L) := fun x j => x j ^ p ^ (n - 1)
  have hrow : ∀ (x : Fin n → L) (i : Fin n),
      (∑ j, algebraMap K L (a i j) * x j ^ p ^ (i : ℕ) = algebraMap K L (b i)) ↔
        (M' *ᵥ φ x) i = c i := by
    intro x i
    have hk : (i : ℕ) + (n - 1 - (i : ℕ)) = n - 1 := by omega
    have hx : ∀ j, (x j ^ p ^ (i : ℕ)) ^ p ^ (n - 1 - (i : ℕ)) = x j ^ p ^ (n - 1) := by
      intro j; rw [← pow_mul, ← pow_add, hk]
    have hx' : ∀ j, (x j ^ p ^ (n - 1 - (i : ℕ))) ^ p ^ (i : ℕ) = x j ^ p ^ (n - 1) := by
      intro j; rw [← pow_mul, ← pow_add, add_comm, hk]
    rw [← (iterateFrobenius L p (n - 1 - (i : ℕ))).injective.eq_iff, map_sum]
    simp only [Matrix.mulVec, dotProduct, M', M, c, φ, RingHom.mapMatrix_apply, Matrix.map_apply,
      Matrix.of_apply, map_mul, iterateFrobenius_def, map_pow, mul_pow, hx, hx']
  have hsys : ∀ x : Fin n → L, (∀ i : Fin n,
      ∑ j, algebraMap K L (a i j) * x j ^ p ^ (i : ℕ) = algebraMap K L (b i)) ↔ M' *ᵥ φ x = c :=
    fun x => ⟨fun h => funext fun i => (hrow x i).1 (h i), fun h i => (hrow x i).2 (congrFun h i)⟩
  have hφi : Function.Injective φ := by
    intro x y h
    funext j
    exact (iterateFrobenius L p (n - 1)).injective
      (by simpa only [iterateFrobenius_def] using congrFun h j)
  have hφs : Function.Surjective φ := by
    intro y
    choose z hz using fun j => IsAlgClosed.exists_pow_nat_eq (y j) (pow_pos hp (n - 1))
    exact ⟨z, funext hz⟩
  have h1 : (∃! x : Fin n → L, ∀ i : Fin n,
      ∑ j, algebraMap K L (a i j) * x j ^ p ^ (i : ℕ) = algebraMap K L (b i)) ↔
        ∃! y, M' *ᵥ y = c := by
    constructor
    · rintro ⟨x, hx, hu⟩
      refine ⟨φ x, (hsys x).1 hx, fun y hy => ?_⟩
      obtain ⟨z, rfl⟩ := hφs y
      rw [hu z ((hsys z).2 hy)]
    · rintro ⟨y, hy, hu⟩
      obtain ⟨x, rfl⟩ := hφs y
      exact ⟨x, (hsys x).2 hy, fun z hz => hφi (hu _ ((hsys z).1 hz))⟩
  rw [h1, lin, ← RingHom.map_det]
  exact map_ne_zero _

end OMA.P370969

theorem OMA.solution : type_of% @OMA.S_mo_370969.main := OMA.P370969.main_proof
