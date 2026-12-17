-- Upstream: statements/mo-438458.lean (declaration OMA.S_mo_438458.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_438458
import Mathlib

open OMA.S_mo_438458 MeasureTheory

namespace OMA.P_mo_438458

theorem adeles_reduced (k : Type) [Field k] [NumberField k] : IsReduced (Adeles k) := by
  refine ⟨fun x hx => ?_⟩
  obtain ⟨n, hn⟩ := hx
  obtain ⟨a, b⟩ := x
  have h1 : a ^ n = 0 := congrArg Prod.fst hn
  have h2 : b ^ n = 0 := congrArg Prod.snd hn
  have ha : a = 0 := by
    funext v
    have := congrFun h1 v
    exact IsReduced.eq_zero _ ⟨n, this⟩
  have hb : b = 0 := by
    apply Subtype.ext
    funext v
    have := congrArg (fun z => z.1 v) h2
    exact IsReduced.eq_zero _ ⟨n, this⟩
  rw [ha, hb]; rfl

theorem det_unip {R M : Type*} [CommRing R] [IsReduced R] [AddCommGroup M] [Module R M]
    [Module.Free R M] [Module.Finite R M] (f : Module.End R M) (hf : IsNilpotent (f - 1)) :
    LinearMap.det f = 1 := by
  have hN : IsNilpotent (1 - f) := by have := hf.neg; rwa [neg_sub] at this
  have hn := Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent
    (hN.map (LinearMap.toMatrixAlgEquiv (Module.Free.chooseBasis R M)))
  have h0 := (hn.map (Polynomial.evalRingHom (1 : R))).eq_zero
  have h1 := LinearMap.eval_charpoly (1 - f) 1
  rw [LinearMap.charpoly_def] at h1
  have h2 : (LinearMap.toMatrixAlgEquiv (Module.Free.chooseBasis R M) (1 - f)).charpoly =
      (LinearMap.toMatrix (Module.Free.chooseBasis R M) (Module.Free.chooseBasis R M)
        (1 - f)).charpoly := rfl
  rw [h2] at h0
  simp only [Polynomial.eval_sub, Polynomial.coe_evalRingHom, Polynomial.eval_pow, Polynomial.eval_X,
    one_pow, sub_eq_zero] at h0
  rw [h0] at h1
  simp at h1
  exact h1.symm

theorem restrict_nil {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (p : M →ₗ[R] M) (L : Submodule R M) (hp : ∀ v ∈ L, p v ∈ L)
    (hn : IsNilpotent (p - 1)) : IsNilpotent (p.restrict hp - 1) := by
  obtain ⟨k, hk⟩ := hn
  refine ⟨k, ?_⟩
  have key : ∀ j (v : L), ((((p.restrict hp - 1 : Module.End R L) ^ j) v : L) : M) = ((p - 1 : Module.End R M) ^ j) (v : M) := by
    intro j
    induction j with
    | zero => intro v; rfl
    | succ j ih =>
      intro v
      rw [pow_succ, Module.End.mul_apply, ih, pow_succ, Module.End.mul_apply]
      congr 1
  ext v
  rw [key, hk]
  rfl

theorem nil_of_pointwise {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (T : Module.End R M) (k : ℕ) (h : ∀ v, ((T - 1 : Module.End R M) ^ k) v = 0) : IsNilpotent (T - 1) :=
  ⟨k, LinearMap.ext h⟩

end OMA.P_mo_438458

open OMA.P_mo_438458 in
theorem OMA.solution : type_of% @OMA.S_mo_438458.main := by
  intro k _ _ V _ _ G H embed hEmbed L _ _ γ N₁ N₂ M N₁k N₂k Mk h₁ h₂ hStab modulus hModulus
    ω hω f hSection φ₁ φ₂ g₁ g₂ _ _ _ μ₁ μ₂ μM _ _
  have hred := adeles_reduced k
  have part1 : ∀ (n₁ : N₁) (n₂ : N₂),
      modulus (detOn L (γ * embed (n₁.val, n₂.val) * γ⁻¹).val (hStab n₁ n₂)) = 1 := by
    intro n₁ n₂
    obtain ⟨k1, hk1⟩ := h₁ n₁
    obtain ⟨k2, hk2⟩ := h₂ n₂
    have hE : ∀ j (x : V × V), ((((embed (n₁.val, n₂.val)).val : (V × V) ≃ₗ[Adeles k] (V × V)).toLinearMap - 1 :
          Module.End (Adeles k) (V × V)) ^ j) x =
        ((((n₁.val.val).toLinearMap - 1 : Module.End (Adeles k) V) ^ j) x.1,
          (((n₂.val.val).toLinearMap - 1 : Module.End (Adeles k) V) ^ j) x.2) := by
      intro j
      induction j with
      | zero => intro x; rfl
      | succ j ih =>
        intro x
        rw [pow_succ', Module.End.mul_apply, ih, pow_succ', Module.End.mul_apply, pow_succ',
          Module.End.mul_apply]
        simp [hEmbed]
    have hC : ∀ j (x : V × V), ((((γ * embed (n₁.val, n₂.val) * γ⁻¹).val :
          (V × V) ≃ₗ[Adeles k] (V × V)).toLinearMap - 1 : Module.End (Adeles k) (V × V)) ^ j) x =
        γ.val (((((embed (n₁.val, n₂.val)).val : (V × V) ≃ₗ[Adeles k] (V × V)).toLinearMap - 1 :
          Module.End (Adeles k) (V × V)) ^ j) (γ.val.symm x)) := by
      intro j
      induction j with
      | zero => intro x; simp
      | succ j ih =>
        intro x
        rw [pow_succ', Module.End.mul_apply, ih, pow_succ', Module.End.mul_apply]
        simp
    have hnil : IsNilpotent ((((γ * embed (n₁.val, n₂.val) * γ⁻¹).val :
          (V × V) ≃ₗ[Adeles k] (V × V)).toLinearMap - 1)) := by
      apply nil_of_pointwise _ (k1 + k2)
      intro x
      rw [hC, hE]
      have a1 : ((n₁.val.val).toLinearMap - 1 : Module.End (Adeles k) V) ^ (k1 + k2) = 0 := by
        rw [add_comm, pow_add, hk1, mul_zero]
      have a2 : ((n₂.val.val).toLinearMap - 1 : Module.End (Adeles k) V) ^ (k1 + k2) = 0 := by
        rw [pow_add, hk2, mul_zero]
      rw [a1, a2]
      simp
    unfold detOn
    rw [det_unip _ (restrict_nil _ L _ hnil), hModulus]
  have part2 : ∀ (n₁ : N₁) (n₂ : N₂) (x : H),
      f (γ * embed (n₁.val, n₂.val) * x) = f (γ * x) := by
    intro n₁ n₂ x
    have := hSection (γ * embed (n₁.val, n₂.val) * γ⁻¹) (γ * x) (hStab n₁ n₂)
    rw [part1, hω, one_mul] at this
    rw [← this]
    congr 1
    group
  refine ⟨part1, part2, ?_⟩
  congr 1
  funext m
  have hf' : ∀ (a : N₁) (b : N₂), f (γ * embed (a.val, b.val) * embed m.out.val * embed (g₁, g₂)) =
      f (γ * embed m.out.val * embed (g₁, g₂)) := by
    intro a b
    rw [mul_assoc (γ * embed (a.val, b.val)), part2, mul_assoc]
  simp_rw [hf']
  rw [integral_const_mul]
  congr 1
  exact integral_prod_mul (μ := μ₁) (ν := μ₂)
    (fun x : LeftQuot N₁k => φ₁ (x.out.val * m.out.val.1 * g₁))
    (fun y : LeftQuot N₂k => φ₂ (y.out.val * m.out.val.2 * g₂))
