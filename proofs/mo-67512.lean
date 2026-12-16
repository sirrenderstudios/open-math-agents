-- Upstream: statements/mo-67512.lean (declaration OMA.S_mo_67512.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_67512
import Mathlib

open WeierstrassCurve WeierstrassCurve.Affine

namespace SB67512

lemma two_tor {F : Type*} [Field F] [DecidableEq F] [NeZero (2 : F)] (W : WeierstrassCurve F)
    (h1 : W.a₁ = 0) (h3 : W.a₃ = 0) (h2 : W.a₂ = 0) (h4 : W.a₄ = 1) (h6 : W.a₆ = 0)
    {x y : F} (h : W.toAffine.Nonsingular x y)
    (hq : Point.some x y h + Point.some x y h = 0) : y = 0 ∧ x * (x ^ 2 + 1) = 0 := by
  have e := eq_neg_of_add_eq_zero_left hq
  rw [Point.neg_some, Point.some.injEq] at e
  have hy : y = 0 := by
    have := e.2
    simp only [Affine.negY, h1, h3, zero_mul, sub_zero] at this
    have h2y : (2 : F) * y = 0 := by linear_combination this
    rcases mul_eq_zero.mp h2y with h' | h'
    · exact absurd h' (NeZero.ne 2)
    · exact h'
  refine ⟨hy, ?_⟩
  have eq := h.1
  rw [Affine.equation_iff, h1, h2, h3, h4, h6, hy] at eq
  linear_combination -eq

theorem final : type_of% @OMA.S_mo_67512.main := by
  let W : WeierstrassCurve ℝ := ⟨0, 0, 0, 1, 0⟩
  have hW : W.Δ = -64 := by
    simp only [W, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    norm_num
  have h0 : W.toAffine.Nonsingular 0 0 := by
    rw [Affine.nonsingular_iff']
    refine ⟨?_, Or.inl ?_⟩
    · rw [Affine.equation_iff]; simp [W]
    · simp [W]
  have hP : Point.some 0 0 h0 + Point.some 0 0 h0 = 0 :=
    Point.add_self_of_Y_eq (by simp [W, Affine.negY])
  refine ⟨W, ⟨by rw [hW]; norm_num⟩, ⟨Point.some 0 0 h0, ?_⟩, ?_, inferInstance,
    { formallyEtale := Algebra.FormallyEtale.of_isSeparable ℝ ℂ
      finitePresentation := Algebra.FinitePresentation.of_finiteType.mp inferInstance }, ?_⟩
  · exact addOrderOf_eq_prime (by rw [two_nsmul]; exact hP) (by intro h; cases h)
  · rintro ⟨e⟩
    have key : ∀ q : OMA.S_mo_67512.twoTorsion W, q ≠ 0 → (q : W.toAffine.Point) = Point.some 0 0 h0 := by
      rintro ⟨q, hq⟩ hne
      have hq2 : q + q = 0 := by
        have := hq
        rw [OMA.S_mo_67512.twoTorsion, AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply, two_nsmul] at this
        exact this
      cases q with
      | zero => exact absurd (Subtype.ext rfl) hne
      | some x y h =>
        obtain ⟨hy, hx⟩ := two_tor W rfl rfl rfl rfl rfl h hq2
        have hx0 : x = 0 := by
          rcases mul_eq_zero.mp hx with h' | h'
          · exact h'
          · nlinarith [sq_nonneg x]
        subst hx0; subst hy; rfl
    have n1 : e (1, 0) ≠ 0 := by
      rw [ne_eq, AddEquivClass.map_eq_zero_iff]; intro h; exact absurd (congrArg Prod.fst h) (by decide)
    have n2 : e (0, 1) ≠ 0 := by
      rw [ne_eq, AddEquivClass.map_eq_zero_iff]; intro h; exact absurd (congrArg Prod.snd h) (by decide)
    have := e.injective (Subtype.ext ((key _ n1).trans (key _ n2).symm))
    exact absurd (congrArg Prod.fst this) (by decide)
  · have hc : W.baseChange ℂ = (⟨0, 0, 0, 1, 0⟩ : WeierstrassCurve ℂ) := by
      ext <;> simp [W, WeierstrassCurve.baseChange]
    rw [hc]
    set V : WeierstrassCurve ℂ := ⟨0, 0, 0, 1, 0⟩ with hV
    have ns : ∀ x : ℂ, x * (x ^ 2 + 1) = 0 → V.toAffine.Nonsingular x 0 := by
      intro x hx
      rw [Affine.nonsingular_iff']
      refine ⟨?_, ?_⟩
      · rw [Affine.equation_iff]; simp only [V]; linear_combination -hx
      · rcases mul_eq_zero.mp hx with h | h
        · left; simp [V, h]
        · left; simp only [V]
          have : x ^ 2 = -1 := by linear_combination h
          rw [this]; norm_num
    have nA := ns 0 (by ring)
    have nB := ns Complex.I (by rw [Complex.I_sq]; ring)
    have nC := ns (-Complex.I) (by rw [neg_sq, Complex.I_sq]; ring)
    have self0 : ∀ x (h : V.toAffine.Nonsingular x 0), Point.some x 0 h + Point.some x 0 h = 0 :=
      fun x h => Point.add_self_of_Y_eq (by simp [V, Affine.negY])
    have mem : ∀ x (h : V.toAffine.Nonsingular x 0), Point.some x 0 h ∈ OMA.S_mo_67512.twoTorsion V := by
      intro x h
      rw [OMA.S_mo_67512.twoTorsion, AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply, two_nsmul]
      exact self0 x h
    have hIne : (0 : ℂ) ≠ Complex.I := fun h => Complex.I_ne_zero h.symm
    have hAB : Point.some 0 0 nA + Point.some Complex.I 0 nB = Point.some (-Complex.I) 0 nC := by
      rw [Point.add_of_X_ne hIne, Point.some.injEq]
      rw [Affine.slope_of_X_ne hIne]
      constructor
      · simp [V, Affine.addX]
      · simp [V, Affine.addY, Affine.negAddY, Affine.negY, Affine.addX]
    let T := OMA.S_mo_67512.twoTorsion V
    let a : T := ⟨_, mem 0 nA⟩
    let b : T := ⟨_, mem Complex.I nB⟩
    let c : T := ⟨_, mem (-Complex.I) nC⟩
    have ha : a + a = 0 := Subtype.ext (self0 0 nA)
    have hb : b + b = 0 := Subtype.ext (self0 Complex.I nB)
    have hab : a + b = c := Subtype.ext hAB
    let l1 : ZMod 2 →+ T := ZMod.lift 2 ⟨zmultiplesHom T a, by simp [two_zsmul, ha]⟩
    let l2 : ZMod 2 →+ T := ZMod.lift 2 ⟨zmultiplesHom T b, by simp [two_zsmul, hb]⟩
    have l11 : l1 1 = a := by
      have := ZMod.lift_coe 2 ⟨zmultiplesHom T a, by simp [two_zsmul, ha]⟩ 1
      simpa using this
    have l21 : l2 1 = b := by
      have := ZMod.lift_coe 2 ⟨zmultiplesHom T b, by simp [two_zsmul, hb]⟩ 1
      simpa using this
    let f : ZMod 2 × ZMod 2 →+ T := l1.coprod l2
    have fv : ∀ u v, f (u, v) = l1 u + l2 v := fun u v => rfl
    have z2 : ∀ u : ZMod 2, u = 0 ∨ u = 1 := by decide
    have ane : a ≠ 0 := fun h => by
      have := congrArg Subtype.val h; cases this
    have bne : b ≠ 0 := fun h => by
      have := congrArg Subtype.val h; cases this
    have cne : c ≠ 0 := fun h => by
      have := congrArg Subtype.val h; cases this
    have inj : Function.Injective f := by
      rw [injective_iff_map_eq_zero]
      rintro ⟨u, v⟩ h
      rw [fv] at h
      rcases z2 u with rfl | rfl <;> rcases z2 v with rfl | rfl
      · rfl
      · simp [l21] at h; exact absurd h bne
      · simp [l11] at h; exact absurd h ane
      · rw [l11, l21, hab] at h; exact absurd h cne
    have surj : Function.Surjective f := by
      rintro ⟨q, hq⟩
      have hq2 : q + q = 0 := by
        have hq' : q ∈ OMA.S_mo_67512.twoTorsion V := hq
        rw [OMA.S_mo_67512.twoTorsion] at hq'
        rw [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply, two_nsmul] at hq'
        exact hq'
      cases q with
      | zero => exact ⟨(0, 0), by rw [fv, map_zero, map_zero, zero_add]; rfl⟩
      | some x y h =>
        obtain ⟨hy, hx⟩ := two_tor V rfl rfl rfl rfl rfl h hq2
        subst hy
        have hx3 : x * (x - Complex.I) * (x + Complex.I) = 0 := by
          have : x * (x - Complex.I) * (x + Complex.I) = x * (x ^ 2 + 1) := by
            ring_nf; rw [Complex.I_sq]; ring
          rw [this, hx]
        rcases mul_eq_zero.mp hx3 with h' | h'
        · rcases mul_eq_zero.mp h' with h'' | h''
          · subst h''; exact ⟨(1, 0), by rw [fv, l11]; simp; rfl⟩
          · have : x = Complex.I := sub_eq_zero.mp h''
            subst this; exact ⟨(0, 1), by rw [fv, l21]; simp; rfl⟩
        · have : x = -Complex.I := eq_neg_of_add_eq_zero_left h'
          subst this; exact ⟨(1, 1), by rw [fv, l11, l21, hab]⟩
    exact ⟨AddEquiv.ofBijective f ⟨inj, surj⟩⟩

end SB67512

theorem OMA.solution : type_of% @OMA.S_mo_67512.main := SB67512.final
