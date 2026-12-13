-- Upstream: statements/mo-461939.lean (declaration OMA.S_mo_461939.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_461939
import Mathlib

open OMA.S_mo_461939

def OMA.aux1 (R : CRing) : CommRing R.carrier :=
  letI : Add R.carrier := ⟨R.add⟩
  letI : Mul R.carrier := ⟨R.mul⟩
  letI : Neg R.carrier := ⟨R.neg⟩
  letI : Zero R.carrier := ⟨R.zero⟩
  letI : One R.carrier := ⟨R.one⟩
  CommRing.ofMinimalAxioms R.add_assoc R.zero_add R.add_left_neg R.mul_assoc R.mul_comm
    R.one_mul R.left_distrib

theorem OMA.aux2 (R : CRing) : ∃ inst : CommRing R.carrier,
    (∀ a b : R.carrier, R.add a b = a + b) ∧ (∀ a b : R.carrier, R.mul a b = a * b) ∧
    R.zero = (0 : R.carrier) ∧ R.one = (1 : R.carrier) ∧ (∀ a : R.carrier, R.neg a = -a) :=
  ⟨OMA.aux1 R, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl, fun _ => rfl⟩

theorem OMA.aux3 (R : CRing) (hKL : KockLawvere R) (h01 : R.zero ≠ R.one) : False := by
  obtain ⟨inst, hadd, hmul, hzero, hone, hneg⟩ := OMA.aux2 R
  classical
  have hall : ∀ d : D R, d.val = R.zero := by
    obtain ⟨b, hb, -⟩ := hKL (fun d => if d.val = R.zero then R.zero else R.one)
    intro d
    by_contra hd
    have h := hb d
    have hz : (zeroD R).val = R.zero := rfl
    simp only [if_neg hd, if_pos hz] at h
    have hd2 : R.mul d.val d.val = R.zero := d.2
    simp only [hadd, hmul, hzero, hone] at h hd2
    apply h01
    rw [hzero, hone]
    linear_combination (-(1 + b * d.val)) * h - b * b * hd2
  obtain ⟨c, hc, hu⟩ := hKL (fun _ => R.zero)
  have e0 := hu R.zero (fun d => by
    show R.zero = R.add R.zero (R.mul R.zero d.val)
    simp only [hadd, hmul, hzero]; ring)
  have e1 := hu R.one (fun d => by
    show R.zero = R.add R.zero (R.mul R.one d.val)
    rw [hall d]; simp only [hadd, hmul, hzero, hone]; ring)
  exact h01 (e0.trans e1.symm)

theorem OMA.aux9 (R : CRing) (x : R.carrier) : R.add x R.zero = x := by
  rw [R.add_comm, R.zero_add]

theorem OMA.aux10 (R : CRing) (u v : R.carrier) : R.add u (R.mul v R.zero) = u := by
  obtain ⟨inst, hadd, hmul, hzero, hone, hneg⟩ := OMA.aux2 R
  simp only [hadd, hmul, hzero]; ring

theorem OMA.aux11 (R : CRing) (b : R.carrier) :
    R.add R.zero (R.add (R.mul b R.one) (R.mul R.zero R.zero)) = b := by
  obtain ⟨inst, hadd, hmul, hzero, hone, hneg⟩ := OMA.aux2 R
  simp only [hadd, hmul, hzero, hone]; ring

def OMA.aux4 (A : CRing) : CRing where
  carrier := A.carrier × A.carrier
  zero := (A.zero, A.zero)
  one := (A.one, A.zero)
  add p q := (A.add p.1 q.1, A.add p.2 q.2)
  mul p q := (A.mul p.1 q.1, A.add (A.mul p.1 q.2) (A.mul p.2 q.1))
  neg p := (A.neg p.1, A.neg p.2)
  add_assoc := by
    intro a b c
    obtain ⟨inst, hadd, hmul, hzero, hone, hneg⟩ := OMA.aux2 A
    apply Prod.ext <;> dsimp only <;> simp only [hadd, hmul, hzero, hone, hneg] <;> ring
  zero_add := by
    intro a
    obtain ⟨inst, hadd, hmul, hzero, hone, hneg⟩ := OMA.aux2 A
    apply Prod.ext <;> dsimp only <;> simp only [hadd, hmul, hzero, hone, hneg] <;> ring
  add_comm := by
    intro a b
    obtain ⟨inst, hadd, hmul, hzero, hone, hneg⟩ := OMA.aux2 A
    apply Prod.ext <;> dsimp only <;> simp only [hadd, hmul, hzero, hone, hneg] <;> ring
  add_left_neg := by
    intro a
    obtain ⟨inst, hadd, hmul, hzero, hone, hneg⟩ := OMA.aux2 A
    apply Prod.ext <;> dsimp only <;> simp only [hadd, hmul, hzero, hone, hneg] <;> ring
  mul_assoc := by
    intro a b c
    obtain ⟨inst, hadd, hmul, hzero, hone, hneg⟩ := OMA.aux2 A
    apply Prod.ext <;> dsimp only <;> simp only [hadd, hmul, hzero, hone, hneg] <;> ring
  one_mul := by
    intro a
    obtain ⟨inst, hadd, hmul, hzero, hone, hneg⟩ := OMA.aux2 A
    apply Prod.ext <;> dsimp only <;> simp only [hadd, hmul, hzero, hone, hneg] <;> ring
  mul_comm := by
    intro a b
    obtain ⟨inst, hadd, hmul, hzero, hone, hneg⟩ := OMA.aux2 A
    apply Prod.ext <;> dsimp only <;> simp only [hadd, hmul, hzero, hone, hneg] <;> ring
  left_distrib := by
    intro a b c
    obtain ⟨inst, hadd, hmul, hzero, hone, hneg⟩ := OMA.aux2 A
    apply Prod.ext <;> dsimp only <;> simp only [hadd, hmul, hzero, hone, hneg] <;> ring

def OMA.aux8 (A : CRing) : D (OMA.aux4 A) :=
  ⟨(A.zero, A.one), by
    obtain ⟨inst, hadd, hmul, hzero, hone, hneg⟩ := OMA.aux2 A
    show ((A.mul A.zero A.zero, A.add (A.mul A.zero A.one) (A.mul A.one A.zero)) :
      A.carrier × A.carrier) = (A.zero, A.zero)
    refine Prod.ext ?_ ?_ <;> dsimp only <;> simp only [hadd, hmul, hzero, hone] <;> ring⟩

def OMA.aux5 (A : CRing) : OMA.S_mo_461939.RingHom A (OMA.aux4 A) where
  toFun a := (a, A.zero)
  map_zero := rfl
  map_one := rfl
  map_add x y := by
    obtain ⟨inst, hadd, hmul, hzero, hone, hneg⟩ := OMA.aux2 A
    show ((A.add x y, A.zero) : A.carrier × A.carrier) = (A.add x y, A.add A.zero A.zero)
    refine Prod.ext rfl ?_
    dsimp only; simp only [hadd, hzero]; ring
  map_mul x y := by
    obtain ⟨inst, hadd, hmul, hzero, hone, hneg⟩ := OMA.aux2 A
    show ((A.mul x y, A.zero) : A.carrier × A.carrier) =
      (A.mul x y, A.add (A.mul x A.zero) (A.mul A.zero y))
    refine Prod.ext rfl ?_
    dsimp only; simp only [hadd, hmul, hzero]; ring

def OMA.aux6 {A B : CRing} (φ : OMA.S_mo_461939.RingHom A B) (d : D B) :
    OMA.S_mo_461939.RingHom (OMA.aux4 A) B where
  toFun p := B.add (φ.toFun p.1) (B.mul (φ.toFun p.2) d.val)
  map_zero := by
    obtain ⟨inst, hadd, hmul, hzero, hone, hneg⟩ := OMA.aux2 B
    show B.add (φ.toFun A.zero) (B.mul (φ.toFun A.zero) d.val) = B.zero
    rw [φ.map_zero]; simp only [hadd, hmul, hzero]; ring
  map_one := by
    obtain ⟨inst, hadd, hmul, hzero, hone, hneg⟩ := OMA.aux2 B
    show B.add (φ.toFun A.one) (B.mul (φ.toFun A.zero) d.val) = B.one
    rw [φ.map_zero, φ.map_one]; simp only [hadd, hmul, hzero, hone]; ring
  map_add x y := by
    obtain ⟨inst, hadd, hmul, hzero, hone, hneg⟩ := OMA.aux2 B
    show B.add (φ.toFun (A.add x.1 y.1)) (B.mul (φ.toFun (A.add x.2 y.2)) d.val) =
      B.add (B.add (φ.toFun x.1) (B.mul (φ.toFun x.2) d.val))
        (B.add (φ.toFun y.1) (B.mul (φ.toFun y.2) d.val))
    rw [φ.map_add, φ.map_add]; simp only [hadd, hmul]; ring
  map_mul x y := by
    obtain ⟨inst, hadd, hmul, hzero, hone, hneg⟩ := OMA.aux2 B
    show B.add (φ.toFun (A.mul x.1 y.1))
        (B.mul (φ.toFun (A.add (A.mul x.1 y.2) (A.mul x.2 y.1))) d.val) =
      B.mul (B.add (φ.toFun x.1) (B.mul (φ.toFun x.2) d.val))
        (B.add (φ.toFun y.1) (B.mul (φ.toFun y.2) d.val))
    have hd : B.mul d.val d.val = B.zero := d.2
    rw [φ.map_mul, φ.map_add, φ.map_mul, φ.map_mul]
    simp only [hadd, hmul, hzero] at hd ⊢
    linear_combination (-(φ.toFun x.2 * φ.toFun y.2)) * hd

theorem OMA.aux7 {A B : CRing} (f g : OMA.S_mo_461939.RingHom A B) (h : f.toFun = g.toFun) :
    f = g := by
  obtain ⟨f, _, _, _, _⟩ := f
  obtain ⟨g, _, _, _, _⟩ := g
  dsimp only at h
  subst h
  rfl

theorem OMA.aux12 {A B : CRing} (φ : OMA.S_mo_461939.RingHom A B) (d : D B) :
    OMA.S_mo_461939.RingHom.comp (OMA.aux6 φ d) (OMA.aux5 A) = φ := by
  obtain ⟨inst, hadd, hmul, hzero, hone, hneg⟩ := OMA.aux2 B
  apply OMA.aux7
  funext x
  show B.add (φ.toFun x) (B.mul (φ.toFun A.zero) d.val) = φ.toFun x
  rw [φ.map_zero]; simp only [hadd, hmul, hzero]; ring

theorem OMA.aux13 {A B : CRing} (φ : OMA.S_mo_461939.RingHom A B) (d : D B) :
    mapD (OMA.aux6 φ d) (OMA.aux8 A) = d := by
  obtain ⟨inst, hadd, hmul, hzero, hone, hneg⟩ := OMA.aux2 B
  apply Subtype.ext
  show B.add (φ.toFun A.zero) (B.mul (φ.toFun A.one) d.val) = d.val
  rw [φ.map_zero, φ.map_one]; simp only [hadd, hmul, hzero, hone]; ring

theorem OMA.solution : type_of% @OMA.S_mo_461939.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R hKL
    obtain ⟨inst, hadd, hmul, hzero, hone, hneg⟩ := OMA.aux2 R
    have micro : ∀ a b : R.carrier, (∀ d : D R, R.mul a d.val = R.mul b d.val) → a = b := by
      intro a b h
      obtain ⟨c, hc, hu⟩ := hKL (fun d => R.mul a d.val)
      have ha := hu a (fun d => by
        show R.mul a d.val = R.add (R.mul a R.zero) (R.mul a d.val)
        simp only [hadd, hmul, hzero]; ring)
      have hb := hu b (fun d => by
        show R.mul a d.val = R.add (R.mul a R.zero) (R.mul b d.val)
        rw [h d]; simp only [hadd, hmul, hzero]; ring)
      exact ha.trans hb.symm
    refine ⟨micro, fun h01 hall => h01 (micro _ _ (fun d => by
      rw [hall d]; simp only [hmul, hzero, hone]; ring))⟩
  · intro R hKL h01
    exact (OMA.aux3 R hKL h01).elim
  · intro R hKL h01
    exact (OMA.aux3 R hKL h01).elim
  · intro R hKL
    obtain ⟨inst, hadd, hmul, hzero, hone, hneg⟩ := OMA.aux2 R
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro f x
      obtain ⟨b, hb, hu⟩ := hKL (fun d => f (R.add x d.val))
      refine ⟨b, ?_, ?_⟩
      · intro d
        have h : f (R.add x d.val) = R.add (f (R.add x R.zero)) (R.mul b d.val) := hb d
        rw [OMA.aux9] at h
        exact h
      · intro y' hy'
        apply hu
        intro d
        show f (R.add x d.val) = R.add (f (R.add x R.zero)) (R.mul y' d.val)
        rw [OMA.aux9]
        exact hy' d
    · intro f g x y₁ y₂ h1 h2 d
      show R.add (f (R.add x d.val)) (g (R.add x d.val)) =
        R.add (R.add (f x) (g x)) (R.mul (R.add y₁ y₂) d.val)
      rw [h1 d, h2 d]
      simp only [hadd, hmul]; ring
    · intro f g x y₁ y₂ h1 h2 d
      show R.mul (f (R.add x d.val)) (g (R.add x d.val)) =
        R.add (R.mul (f x) (g x)) (R.mul (R.add (R.mul y₁ (g x)) (R.mul (f x) y₂)) d.val)
      rw [h1 d, h2 d]
      have hd : R.mul d.val d.val = R.zero := d.2
      simp only [hadd, hmul, hzero] at hd ⊢
      linear_combination y₁ * y₂ * hd
    · intro f g x y₁ y₂ h1 h2 d
      show g (f (R.add x d.val)) = R.add (g (f x)) (R.mul (R.mul y₂ y₁) d.val)
      rw [h1 d]
      have hd : R.mul d.val d.val = R.zero := d.2
      have hd' : R.mul (R.mul y₁ d.val) (R.mul y₁ d.val) = R.zero := by
        simp only [hadd, hmul, hzero] at hd ⊢
        linear_combination y₁ * y₁ * hd
      have h3 : g (R.add (f x) (R.mul y₁ d.val)) =
          R.add (g (f x)) (R.mul y₂ (R.mul y₁ d.val)) := h2 ⟨_, hd'⟩
      rw [h3]
      simp only [hadd, hmul]; ring
  · exact ⟨⟨ℤ, 0, 1, (· + ·), (· * ·), fun a => -a, add_assoc, zero_add, add_comm,
      neg_add_cancel, mul_assoc, one_mul, mul_comm, mul_add⟩, zero_ne_one⟩
  · intro A f
    have key : ∀ (B : CRing) (φ : OMA.S_mo_461939.RingHom A B) (d : D B), f.app B φ d =
        B.add (φ.toFun (f.app (OMA.aux4 A) (OMA.aux5 A) (OMA.aux8 A)).1)
          (B.mul (φ.toFun (f.app (OMA.aux4 A) (OMA.aux5 A) (OMA.aux8 A)).2) d.val) := by
      intro B φ d
      have h := f.natural (OMA.aux6 φ d) (OMA.aux5 A) (OMA.aux8 A)
      rw [OMA.aux12, OMA.aux13] at h
      exact h.symm
    have ha0 : f.app A (OMA.S_mo_461939.RingHom.id A) (zeroD A) =
        (f.app (OMA.aux4 A) (OMA.aux5 A) (OMA.aux8 A)).1 :=
      (key A (OMA.S_mo_461939.RingHom.id A) (zeroD A)).trans (OMA.aux10 A _ _)
    refine ⟨(f.app (OMA.aux4 A) (OMA.aux5 A) (OMA.aux8 A)).2,
      fun B φ d => by rw [ha0]; exact key B φ d, fun b' hb' => ?_⟩
    have h := congrArg Prod.snd (hb' (OMA.aux4 A) (OMA.aux5 A) (OMA.aux8 A))
    have h2 : (f.app (OMA.aux4 A) (OMA.aux5 A) (OMA.aux8 A)).2 =
        A.add A.zero (A.add (A.mul b' A.one) (A.mul A.zero A.zero)) := h
    exact (h2.trans (OMA.aux11 A b')).symm
  · intro A f x
    obtain ⟨P, hP⟩ : ∃ P : A.carrier × A.carrier, P = f.app (OMA.aux4 A) (OMA.aux5 A)
        ((OMA.aux4 A).add ((OMA.aux5 A).toFun x) (OMA.aux8 A).val) := ⟨_, rfl⟩
    have key : ∀ (B : CRing) (φ : OMA.S_mo_461939.RingHom A B) (d : D B),
        f.app B φ (B.add (φ.toFun x) d.val) =
          B.add (φ.toFun P.1) (B.mul (φ.toFun P.2) d.val) := by
      intro B φ d
      have h := f.natural (OMA.aux6 φ d) (OMA.aux5 A)
        ((OMA.aux4 A).add ((OMA.aux5 A).toFun x) (OMA.aux8 A).val)
      rw [OMA.aux12, ← hP] at h
      have hz : (OMA.aux6 φ d).toFun ((OMA.aux4 A).add ((OMA.aux5 A).toFun x) (OMA.aux8 A).val)
          = B.add (φ.toFun x) d.val := by
        show B.add (φ.toFun (A.add x A.zero)) (B.mul (φ.toFun (A.add A.zero A.one)) d.val) = _
        rw [OMA.aux9, A.zero_add, φ.map_one, B.one_mul]
      rw [hz] at h
      exact h.symm
    have key0 : ∀ (B : CRing) (φ : OMA.S_mo_461939.RingHom A B),
        f.app B φ (φ.toFun x) = φ.toFun P.1 := by
      intro B φ
      have h := key B φ (zeroD B)
      have e : B.add (φ.toFun x) (zeroD B).val = φ.toFun x := OMA.aux9 B _
      rw [e] at h
      rw [h]
      exact OMA.aux10 B _ _
    refine ⟨P.2, fun B φ d => by rw [key B φ d, key0 B φ], fun y' hy' => ?_⟩
    have h := hy' (OMA.aux4 A) (OMA.aux5 A) (OMA.aux8 A)
    rw [key0 (OMA.aux4 A) (OMA.aux5 A), ← hP] at h
    have h2 : P.2 = A.add A.zero (A.add (A.mul y' A.one) (A.mul A.zero A.zero)) :=
      congrArg Prod.snd h
    exact (h2.trans (OMA.aux11 A y')).symm
