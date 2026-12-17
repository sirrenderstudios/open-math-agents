-- Upstream: statements/mo-79821.lean (declaration OMA.S_mo_79821.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_79821
import Mathlib

open OMA.S_mo_79821

namespace OMA.P_mo_79821

section general

variable {R : CommRingData} {M : StarAlg R}

theorem r_cancel {x y z : R.Carrier} (h : R.add x z = R.add y z) : x = y := by
  have h2 := congrArg (fun t => R.add t (R.neg z)) h
  simp only [R.add_assoc, R.add_neg, R.add_zero] at h2
  exact h2

theorem m_cancel {x y z : M.Carrier} (h : M.add x z = M.add y z) : x = y := by
  have h2 := congrArg (fun t => M.add t (M.neg z)) h
  simp only [M.add_assoc, M.add_neg, M.add_zero] at h2
  exact h2

theorem m_eq_of_sub {x y : M.Carrier} (h : M.add x (M.neg y) = M.zero) : x = y := by
  have h2 : M.add (M.add x (M.neg y)) y = M.add M.zero y := by rw [h]
  rw [M.add_assoc, M.add_comm (M.neg y) y, M.add_neg, M.add_zero, M.zero_add] at h2
  exact h2

theorem r_eq_of_sub {x y : R.Carrier} (h : R.add x (R.neg y) = R.zero) : x = y := by
  have h2 : R.add (R.add x (R.neg y)) y = R.add R.zero y := by rw [h]
  rw [R.add_assoc, R.add_comm (R.neg y) y, R.add_neg, R.add_zero, R.zero_add] at h2
  exact h2

theorem phi_zero (φ : LinearFunc M) : φ.toFun M.zero = R.zero := by
  have h := φ.map_add M.zero M.zero
  rw [M.zero_add] at h
  apply r_cancel (z := φ.toFun M.zero)
  rw [R.zero_add]
  exact h.symm

theorem phi_neg (φ : LinearFunc M) (x : M.Carrier) :
    φ.toFun (M.neg x) = R.neg (φ.toFun x) := by
  apply r_cancel (z := φ.toFun x)
  rw [← φ.map_add, M.add_comm, M.add_neg, phi_zero, R.add_comm, R.add_neg]

theorem mul_zero' (z : M.Carrier) : M.mul z M.zero = M.zero := by
  have h := M.left_distrib z M.zero M.zero
  rw [M.zero_add] at h
  apply m_cancel (z := M.mul z M.zero)
  rw [M.zero_add]
  exact h.symm

theorem mul_neg' (z x : M.Carrier) : M.mul z (M.neg x) = M.neg (M.mul z x) := by
  apply m_cancel (z := M.mul z x)
  rw [← M.left_distrib, M.add_comm (M.neg x), M.add_neg, M.add_comm (M.neg _), M.add_neg,
    mul_zero']

theorem phi_mul_sub_zero (φ : LinearFunc M) {z u v : M.Carrier}
    (h : φ.toFun (M.mul z u) = φ.toFun (M.mul z v)) :
    φ.toFun (M.mul z (M.add u (M.neg v))) = R.zero := by
  rw [M.left_distrib, mul_neg', φ.map_add, phi_neg, h, R.add_neg]

theorem vanish {A : SubStarAlg M} {φ : LinearFunc M} (hf : IsFaithful φ) (E : CondExp M A)
    (hE : PreservesState E φ) (d : M.Carrier) (hd : A.mem d)
    (h : ∀ b, A.mem b → φ.toFun (M.mul b d) = R.zero) : d = M.zero := by
  apply hf d
  intro y
  rw [← hE, E.bimod_right _ _ hd]
  exact h _ (E.range_mem _)

theorem uniq {A : SubStarAlg M} {φ : LinearFunc M} (hf : IsFaithful φ) (E1 E2 : CondExp M A)
    (h1 : PreservesState E1 φ) (h2 : PreservesState E2 φ) (x : M.Carrier) :
    E1.toFun x = E2.toFun x := by
  apply m_eq_of_sub
  apply vanish hf E1 h1 _ (A.add_mem (E1.range_mem x) (A.neg_mem (E2.range_mem x)))
  intro b hb
  apply phi_mul_sub_zero
  rw [← E1.bimod_left _ _ hb, ← E2.bimod_left _ _ hb, h1, h2]

theorem cent {A : SubStarAlg M} (hA : IsAbelianSub A) {φ : LinearFunc M} (E : CondExp M A)
    (hE : PreservesState E φ) (a : M.Carrier) (ha : A.mem a) : InCentralizer φ a := by
  intro x
  rw [← hE (M.mul a x), ← hE (M.mul x a), E.bimod_left _ _ ha, E.bimod_right _ _ ha,
    hA _ _ ha (E.range_mem x)]

theorem phi_sigma {φ : LinearFunc M} (σ : ModularAut M φ) (z : M.Carrier) :
    φ.toFun (σ.toFun z) = φ.toFun z := by
  have h := σ.kms z M.one
  rw [M.mul_one, M.one_mul] at h
  exact h.symm

theorem cent_iff {φ : LinearFunc M} (hf : IsFaithful φ) (σ : ModularAut M φ) (a : M.Carrier) :
    InCentralizer φ a ↔ σ.toFun a = a := by
  constructor
  · intro h
    apply m_eq_of_sub
    apply hf
    intro y
    apply phi_mul_sub_zero
    rw [← σ.kms, h]
  · intro h x
    rw [σ.kms, h]

theorem E_sigma {A : SubStarAlg M} (hA : IsAbelianSub A) {φ : LinearFunc M} (hf : IsFaithful φ)
    (σ : ModularAut M φ) (E : CondExp M A) (hE : PreservesState E φ) (x : M.Carrier) :
    E.toFun (σ.toFun x) = E.toFun x := by
  apply m_eq_of_sub
  apply vanish hf E hE _ (A.add_mem (E.range_mem _) (A.neg_mem (E.range_mem _)))
  intro b hb
  apply phi_mul_sub_zero
  rw [← E.bimod_left _ _ hb, ← E.bimod_left _ _ hb, hE, hE]
  have hb' : σ.toFun b = b := (cent_iff hf σ b).1 (cent hA E hE b hb)
  rw [← phi_sigma σ (M.mul b x), σ.map_mul, hb']

def compF {A : SubStarAlg M} (E : CondExp M A) (ψ : LinearFunc M) : LinearFunc M where
  toFun := fun x => ψ.toFun (E.toFun x)
  map_add := fun x y => by rw [E.map_add, ψ.map_add]
  map_smul := fun r x => by rw [E.map_smul, ψ.map_smul]

theorem p1d {A : SubStarAlg M} (hA : IsAbelianSub A) (E : CondExp M A) (ψ : LinearFunc M)
    (hEf : IsFaithfulCondExp E) (hψ : IsFaithfulOn A ψ) :
    ∃ φ : LinearFunc M,
      IsFaithful φ ∧ PreservesState E φ ∧ ∀ a, A.mem a → InCentralizer φ a := by
  refine ⟨compF E ψ, ?_, ?_, ?_⟩
  · intro x hx
    apply hEf x
    intro y
    apply hψ _ (E.range_mem _)
    intro b hb
    have h := hx (M.mul y b)
    rw [← E.bimod_left _ _ (A.star_mem hb), ← M.mul_assoc, ← M.star_mul]
    exact h
  · intro x
    show ψ.toFun (E.toFun (E.toFun x)) = ψ.toFun (E.toFun x)
    rw [E.idemp _ (E.range_mem x)]
  · intro a ha x
    show ψ.toFun (E.toFun (M.mul a x)) = ψ.toFun (E.toFun (M.mul x a))
    rw [E.bimod_left _ _ ha, E.bimod_right _ _ ha, hA _ _ ha (E.range_mem x)]

theorem p2 {τ : LinearFunc M} (hf : IsFaithful τ) (hT : IsTracial τ) (σ : ModularAut M τ)
    (x : M.Carrier) : σ.toFun x = x := by
  apply m_eq_of_sub
  apply hf
  intro y
  apply phi_mul_sub_zero
  rw [← σ.kms, hT]

def IsP (A : SubStarAlg M) (φ : LinearFunc M) (x p : M.Carrier) : Prop :=
  A.mem p ∧ ∀ b, A.mem b → φ.toFun (M.mul (M.star b) x) = φ.toFun (M.mul (M.star b) p)

theorem P_orth {A : SubStarAlg M} {φ : LinearFunc M} (P : OrthProjData M A φ) (x : M.Carrier) :
    IsP A φ x (P.proj x) := by
  refine ⟨P.proj_mem x, fun b hb => r_eq_of_sub ?_⟩
  rw [← phi_neg, ← φ.map_add, ← mul_neg', ← M.left_distrib]
  exact P.orth x b hb

theorem P_uniq {A : SubStarAlg M} {φ : LinearFunc M} (hfA : IsFaithfulOn A φ)
    {x p q : M.Carrier} (hp : IsP A φ x p) (hq : IsP A φ x q) : p = q := by
  apply m_eq_of_sub
  apply hfA _ (A.add_mem hp.1 (A.neg_mem hq.1))
  intro b hb
  apply phi_mul_sub_zero
  rw [← hp.2 b hb, hq.2 b hb]

theorem IsP_add {A : SubStarAlg M} {φ : LinearFunc M} {x y p q : M.Carrier}
    (hp : IsP A φ x p) (hq : IsP A φ y q) : IsP A φ (M.add x y) (M.add p q) :=
  ⟨A.add_mem hp.1 hq.1, fun b hb => by
    rw [M.left_distrib, M.left_distrib, φ.map_add, φ.map_add, hp.2 b hb, hq.2 b hb]⟩

theorem IsP_smul {A : SubStarAlg M} {φ : LinearFunc M} (r : R.Carrier) {x p : M.Carrier}
    (hp : IsP A φ x p) : IsP A φ (M.smul r x) (M.smul r p) :=
  ⟨A.smul_mem r hp.1, fun b hb => by
    rw [M.smul_mul_right, M.smul_mul_right, φ.map_smul, φ.map_smul, hp.2 b hb]⟩

theorem IsP_self {A : SubStarAlg M} {φ : LinearFunc M} {a : M.Carrier} (ha : A.mem a) :
    IsP A φ a a := ⟨ha, fun _ _ => rfl⟩

theorem IsP_left {A : SubStarAlg M} {φ : LinearFunc M} {a x p : M.Carrier} (ha : A.mem a)
    (hp : IsP A φ x p) : IsP A φ (M.mul a x) (M.mul a p) :=
  ⟨A.mul_mem ha hp.1, fun b hb => by
    have e : ∀ z, M.mul (M.star b) (M.mul a z) = M.mul (M.star (M.mul (M.star a) b)) z :=
      fun z => by rw [M.star_mul, M.star_star, M.mul_assoc]
    rw [e, e]
    exact hp.2 _ (A.mul_mem (A.star_mem ha) hb)⟩

theorem IsP_right {A : SubStarAlg M} {φ : LinearFunc M} {a x p : M.Carrier} (ha : A.mem a)
    (hCa : InCentralizer φ a) (hp : IsP A φ x p) : IsP A φ (M.mul x a) (M.mul p a) :=
  ⟨A.mul_mem hp.1 ha, fun b hb => by
    have e : ∀ z, φ.toFun (M.mul (M.star b) (M.mul z a)) =
        φ.toFun (M.mul (M.star (M.mul b (M.star a))) z) :=
      fun z => by rw [← M.mul_assoc, ← hCa, ← M.mul_assoc, M.star_mul, M.star_star]
    rw [e, e]
    exact hp.2 _ (A.mul_mem hb (A.star_mem ha))⟩

theorem IsP_star {A : SubStarAlg M} {φ : LinearFunc M} (hH : IsHermitian φ)
    (hC : ∀ a, A.mem a → InCentralizer φ a) {x p : M.Carrier}
    (hp : IsP A φ x p) : IsP A φ (M.star x) (M.star p) :=
  ⟨A.star_mem hp.1, fun b hb => by
    have e : ∀ z, φ.toFun (M.mul (M.star b) (M.star z)) =
        φ.toFun (M.mul (M.star (M.star b)) z) :=
      fun z => by rw [← M.star_mul, hH, ← hC b hb, M.star_star]
    rw [e, e]
    exact hp.2 _ (A.star_mem hb)⟩

def mkE {A : SubStarAlg M} {φ : LinearFunc M} (hfA : IsFaithfulOn A φ) (hH : IsHermitian φ)
    (hC : ∀ a, A.mem a → InCentralizer φ a) (P : OrthProjData M A φ) : CondExp M A where
  toFun := P.proj
  map_add := fun x y => P_uniq hfA (P_orth P _) (IsP_add (P_orth P x) (P_orth P y))
  map_smul := fun r x => P_uniq hfA (P_orth P _) (IsP_smul r (P_orth P x))
  range_mem := P.proj_mem
  idemp := fun a ha => P_uniq hfA (P_orth P a) (IsP_self ha)
  bimod_left := fun a x ha => P_uniq hfA (P_orth P _) (IsP_left ha (P_orth P x))
  bimod_right := fun x a ha => P_uniq hfA (P_orth P _) (IsP_right ha (hC a ha) (P_orth P x))
  preserves_star := fun x => P_uniq hfA (P_orth P _) (IsP_star hH hC (P_orth P x))

theorem p3 (A : SubStarAlg M) (φ : LinearFunc M) (hf : IsFaithful φ) (hfA : IsFaithfulOn A φ)
    (hH : IsHermitian φ) (hC : ∀ a, A.mem a → InCentralizer φ a) (P : OrthProjData M A φ) :
    ∃ E : CondExp M A,
      PreservesState E φ ∧ (∀ x, E.toFun x = P.proj x) ∧
      (∀ E' : CondExp M A, PreservesState E' φ → ∀ x, E'.toFun x = E.toFun x) := by
  have hpres : PreservesState (mkE hfA hH hC P) φ := by
    intro x
    have h := (P_orth P x).2 M.one A.one_mem
    rw [M.star_one, M.one_mul, M.one_mul] at h
    exact h.symm
  exact ⟨mkE hfA hH hC P, hpres, fun x => rfl,
    fun E' hE' x => uniq hf E' (mkE hfA hH hC P) hE' hpres x⟩

end general

theorem mk_eq {a b c d a' b' c' d' : Rat} (h1 : a = a') (h2 : b = b') (h3 : c = c')
    (h4 : d = d') : Mat2.mk a b c d = Mat2.mk a' b' c' d' := by
  subst h1 h2 h3 h4; rfl

theorem diag_ab : IsAbelianSub diagSub := by
  intro x y hx hy
  obtain ⟨xa, xb, xc, xd⟩ := x
  obtain ⟨ya, yb, yc, yd⟩ := y
  obtain ⟨h1, h2⟩ := hx
  obtain ⟨h3, h4⟩ := hy
  change xb = 0 at h1
  change xc = 0 at h2
  change yb = 0 at h3
  change yc = 0 at h4
  subst h1 h2 h3 h4
  simp only [mat2Alg, mat2Mul]
  apply mk_eq <;> ring

theorem diag_masa : IsMasa diagSub := by
  refine ⟨diag_ab, ?_⟩
  intro x hx
  obtain ⟨xa, xb, xc, xd⟩ := x
  have h := hx ⟨1, 0, 0, 0⟩ ⟨rfl, rfl⟩
  have hb := congrArg Mat2.b h
  have hc := congrArg Mat2.c h
  simp only [mat2Alg, mat2Mul] at hb hc
  change xb = 0 ∧ xc = 0
  constructor <;> linarith

theorem sym_ab : IsAbelianSub symOffSub := by
  intro x y hx hy
  obtain ⟨xa, xb, xc, xd⟩ := x
  obtain ⟨ya, yb, yc, yd⟩ := y
  obtain ⟨h1, h2⟩ := hx
  obtain ⟨h3, h4⟩ := hy
  change xa = xd at h1
  change xb = xc at h2
  change ya = yd at h3
  change yb = yc at h4
  subst h1 h2 h3 h4
  simp only [mat2Alg, mat2Mul]
  apply mk_eq <;> ring

theorem sym_masa : IsMasa symOffSub := by
  refine ⟨sym_ab, ?_⟩
  intro x hx
  obtain ⟨xa, xb, xc, xd⟩ := x
  have h := hx ⟨0, 1, 1, 0⟩ ⟨rfl, rfl⟩
  have ha := congrArg Mat2.a h
  have hb := congrArg Mat2.b h
  simp only [mat2Alg, mat2Mul] at ha hb
  change xa = xd ∧ xb = xc
  constructor <;> linarith

theorem tr_faithful : IsFaithful trState := by
  intro x hx
  obtain ⟨xa, xb, xc, xd⟩ := x
  have h1 := hx ⟨1, 0, 0, 0⟩
  have h2 := hx ⟨0, 1, 0, 0⟩
  have h3 := hx ⟨0, 0, 1, 0⟩
  have h4 := hx ⟨0, 0, 0, 1⟩
  simp only [trState, mat2Alg, mat2Mul, mat2Star, ratRing] at h1 h2 h3 h4
  show Mat2.mk xa xb xc xd = Mat2.mk 0 0 0 0
  apply mk_eq <;> linarith

theorem tr_tracial : IsTracial trState := by
  intro x y
  obtain ⟨xa, xb, xc, xd⟩ := x
  obtain ⟨ya, yb, yc, yd⟩ := y
  show (1 / 2 : Rat) * ((xa * ya + xb * yc) + (xc * yb + xd * yd)) =
    (1 / 2 : Rat) * ((ya * xa + yb * xc) + (yc * xb + yd * xd))
  ring

def Ed : CondExp mat2Alg diagSub where
  toFun := fun x => ⟨x.a, 0, 0, x.d⟩
  map_add := fun x y => by
    simp only [mat2Alg, mat2Add]
    apply mk_eq <;> ring
  map_smul := fun (r : Rat) x => by
    obtain ⟨xa, xb, xc, xd⟩ := x
    simp only [mat2Alg, mat2Smul]
    apply mk_eq <;> ring
  range_mem := fun x => ⟨rfl, rfl⟩
  idemp := fun a ha => by
    obtain ⟨xa, xb, xc, xd⟩ := a
    obtain ⟨h1, h2⟩ := ha
    change xb = 0 at h1
    change xc = 0 at h2
    subst h1 h2
    rfl
  bimod_left := fun a x ha => by
    obtain ⟨xa, xb, xc, xd⟩ := a
    obtain ⟨h1, h2⟩ := ha
    change xb = 0 at h1
    change xc = 0 at h2
    subst h1 h2
    simp only [mat2Alg, mat2Mul]
    apply mk_eq <;> ring
  bimod_right := fun x a ha => by
    obtain ⟨xa, xb, xc, xd⟩ := a
    obtain ⟨h1, h2⟩ := ha
    change xb = 0 at h1
    change xc = 0 at h2
    subst h1 h2
    simp only [mat2Alg, mat2Mul]
    apply mk_eq <;> ring
  preserves_star := fun x => rfl

def Es : CondExp mat2Alg symOffSub where
  toFun := fun x => ⟨(x.a + x.d) / 2, (x.b + x.c) / 2, (x.b + x.c) / 2, (x.a + x.d) / 2⟩
  map_add := fun x y => by
    simp only [mat2Alg, mat2Add]
    apply mk_eq <;> ring
  map_smul := fun (r : Rat) x => by
    obtain ⟨xa, xb, xc, xd⟩ := x
    simp only [mat2Alg, mat2Smul]
    apply mk_eq <;> ring
  range_mem := fun x => ⟨rfl, rfl⟩
  idemp := fun a ha => by
    obtain ⟨xa, xb, xc, xd⟩ := a
    obtain ⟨h1, h2⟩ := ha
    change xa = xd at h1
    change xb = xc at h2
    subst h1 h2
    apply mk_eq <;> ring
  bimod_left := fun a x ha => by
    obtain ⟨xa, xb, xc, xd⟩ := a
    obtain ⟨h1, h2⟩ := ha
    change xa = xd at h1
    change xb = xc at h2
    subst h1 h2
    simp only [mat2Alg, mat2Mul]
    apply mk_eq <;> ring
  bimod_right := fun x a ha => by
    obtain ⟨xa, xb, xc, xd⟩ := a
    obtain ⟨h1, h2⟩ := ha
    change xa = xd at h1
    change xb = xc at h2
    subst h1 h2
    simp only [mat2Alg, mat2Mul]
    apply mk_eq <;> ring
  preserves_star := fun x => by
    simp only [mat2Alg, mat2Star]
    apply mk_eq <;> ring

theorem pw_faithful : IsFaithful powersState := by
  intro x hx
  obtain ⟨xa, xb, xc, xd⟩ := x
  have h1 := hx ⟨1, 0, 0, 0⟩
  have h2 := hx ⟨0, 1, 0, 0⟩
  have h3 := hx ⟨0, 0, 1, 0⟩
  have h4 := hx ⟨0, 0, 0, 1⟩
  simp only [powersState, mat2Alg, mat2Mul, mat2Star, ratRing] at h1 h2 h3 h4
  show Mat2.mk xa xb xc xd = Mat2.mk 0 0 0 0
  apply mk_eq <;> linarith

theorem pw_not_tracial : ¬ IsTracial powersState := by
  intro h
  have h1 := h ⟨0, 1, 0, 0⟩ ⟨0, 0, 1, 0⟩
  simp only [powersState, mat2Alg, mat2Mul] at h1
  have h2 : (1 / 3 : Rat) * (0 * 0 + 1 * 1) + 2 / 3 * (0 * 0 + 0 * 0) =
      1 / 3 * (0 * 0 + 0 * 0) + 2 / 3 * (1 * 1 + 0 * 0) := h1
  norm_num at h2

theorem diag_cent : ∀ a, diagSub.mem a → InCentralizer powersState a := by
  intro a ha x
  obtain ⟨ya, yb, yc, yd⟩ := x
  obtain ⟨xa, xb, xc, xd⟩ := a
  obtain ⟨h1, h2⟩ := ha
  change xb = 0 at h1
  change xc = 0 at h2
  subst h1 h2
  show (1 / 3 : Rat) * (xa * ya + 0 * yc) + (2 / 3 : Rat) * (0 * yb + xd * yd) =
    (1 / 3 : Rat) * (ya * xa + yb * 0) + (2 / 3 : Rat) * (yc * 0 + yd * xd)
  ring

theorem Ed_faithful : IsFaithfulCondExp Ed := by
  intro x hx
  obtain ⟨xa, xb, xc, xd⟩ := x
  have h1 := congrArg Mat2.a (hx ⟨1, 0, 0, 0⟩)
  have h2 := congrArg Mat2.d (hx ⟨0, 1, 0, 0⟩)
  have h3 := congrArg Mat2.a (hx ⟨0, 0, 1, 0⟩)
  have h4 := congrArg Mat2.d (hx ⟨0, 0, 0, 1⟩)
  simp only [Ed, mat2Alg, mat2Mul, mat2Star, mat2Zero] at h1 h2 h3 h4
  show Mat2.mk xa xb xc xd = Mat2.mk 0 0 0 0
  apply mk_eq <;> linarith

theorem sym_not_inv : ∃ a, symOffSub.mem a ∧ ¬ symOffSub.mem (powersModAut.toFun a) := by
  refine ⟨⟨0, 1, 1, 0⟩, ⟨rfl, rfl⟩, fun h => ?_⟩
  have h2 := h.2
  simp only [powersModAut] at h2
  norm_num at h2

theorem no_Es : ¬ (∃ E : CondExp mat2Alg symOffSub, PreservesState E powersState) := by
  rintro ⟨E, hE⟩
  have h := cent sym_ab E hE ⟨0, 1, 1, 0⟩ ⟨rfl, rfl⟩ ⟨0, 1, 0, 0⟩
  simp only [powersState, mat2Alg, mat2Mul] at h
  have h2 : (1 / 3 : Rat) * (0 * 0 + 1 * 0) + 2 / 3 * (1 * 1 + 0 * 0) =
      1 / 3 * (0 * 0 + 1 * 1) + 2 / 3 * (0 * 1 + 0 * 0) := h
  norm_num at h2

end OMA.P_mo_79821

open OMA.P_mo_79821 in
theorem OMA.solution : type_of% @OMA.S_mo_79821.main := by
  refine ⟨fun R M A hA => ⟨fun φ hf => ⟨uniq hf, fun E hE => cent hA E hE, fun σ =>
      ⟨cent_iff hf σ, fun E hE => ⟨fun a ha => (cent_iff hf σ a).1 (cent hA E hE a ha),
        E_sigma hA hf σ E hE⟩⟩⟩, fun E ψ hEf hψ => p1d hA E ψ hEf hψ⟩,
    fun R M τ hf hT => ⟨fun σ x => p2 hf hT σ x, fun A _ a _ x => hT a x⟩,
    fun R M A φ _ hf hfA hH hC P => p3 A φ hf hfA hH hC P,
    diag_masa, sym_masa, tr_faithful, tr_tracial, ⟨Ed, fun x => rfl⟩, ⟨Es, fun x => ?_⟩,
    pw_faithful, pw_not_tracial, diag_cent, ⟨Ed, Ed_faithful, fun x => rfl⟩, sym_not_inv, no_Es⟩
  obtain ⟨xa, xb, xc, xd⟩ := x
  show (1 / 2 : Rat) * ((xa + xd) / 2 + (xa + xd) / 2) = (1 / 2 : Rat) * (xa + xd)
  ring
