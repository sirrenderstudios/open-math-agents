-- Upstream: statements/mo-503893.lean (declaration OMA.S_mo_503893.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_503893
import Mathlib

open OMA.S_mo_503893

namespace OMA.P_mo_503893

theorem ev {C : VarCat} {X Y Y' Z : C.Obj} {g : C.Hom Y Z} {f : C.Hom X Y}
    {g' : C.Hom Y' Z} {f' : C.Hom X Y'} (h : C.comp g f = C.comp g' f') (x : C.pt X) :
    C.eval g (C.eval f x) = C.eval g' (C.eval f' x) := by
  rw [← C.eval_comp, ← C.eval_comp, h]

theorem zs_zero (G : AbelianGrp) (r : Nat) : zsmul G r G.zero = G.zero := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [zsmul, ih, G.zero_add]

theorem zs_add (G : AbelianGrp) (r : Nat) (a b : G.carrier) :
    zsmul G r (G.add a b) = G.add (zsmul G r a) (zsmul G r b) := by
  induction r with
  | zero => simp only [zsmul, G.zero_add]
  | succ r ih =>
    simp only [zsmul, ih]
    rw [G.add_assoc, G.add_assoc]
    congr 1
    rw [← G.add_assoc, G.add_comm (zsmul G r b) a, G.add_assoc]

theorem fib (C : VarCat) (D : ModuliDetData C) (A : C.Obj) (hA : C.IsAbelian A)
    (f : C.Hom D.M A) (m : D.Jgrp.carrier) (e1 e2 : C.pt D.F) :
    C.eval f (D.cover e1 m) = C.eval f (D.cover e2 m) := by
  obtain ⟨s, hs⟩ := D.slice_hom m
  have := C.ratConn_to_abelian_const D.F_ratConn hA (C.comp f s) e1 e2
  simpa [C.eval_comp, hs] using this

theorem tors (C : VarCat) (D : ModuliDetData C) (A : C.Obj) (hA : C.IsAbelian A)
    (f : C.Hom D.M A) (m xi : D.Jgrp.carrier) (hxi : IsTorsion D.Jgrp D.rank xi) :
    C.eval f (D.cover D.baseFiber (D.Jgrp.add m xi)) = C.eval f (D.cover D.baseFiber m) := by
  rw [← D.cover_torsion D.baseFiber m xi hxi]
  exact fib C D A hA f _ _ _

theorem p1 (C : VarCat) (D : ModuliDetData C) :
    (∀ (A : C.Obj), C.IsAbelian A → ∀ (f : C.Hom D.M A) (x y : C.pt D.M),
      C.eval D.det x = C.eval D.det y → C.eval f x = C.eval f y) ∧
    (∀ p : C.pt D.P, ∃ x : C.pt D.M, C.eval D.det x = p) ∧
    IsAlbanese C D.det := by
  have hconst : ∀ (A : C.Obj), C.IsAbelian A → ∀ (f : C.Hom D.M A) (x y : C.pt D.M),
      C.eval D.det x = C.eval D.det y → C.eval f x = C.eval f y := by
    intro A hA f x y hxy
    obtain ⟨e, m, rfl⟩ := D.cover_surj x
    obtain ⟨e', m', rfl⟩ := D.cover_surj y
    rw [D.det_cover, D.det_cover] at hxy
    have hr := congrArg D.shiftInv hxy
    rw [D.shift_left, D.shift_left] at hr
    let xi := D.Jgrp.add m' (D.Jgrp.neg m)
    have hxi : IsTorsion D.Jgrp D.rank xi := by
      unfold IsTorsion
      have h0 : D.Jgrp.add (zsmul D.Jgrp D.rank m) (zsmul D.Jgrp D.rank (D.Jgrp.neg m)) = D.Jgrp.zero := by
        rw [← zs_add, D.Jgrp.add_neg_cancel, zs_zero]
      show zsmul D.Jgrp D.rank (D.Jgrp.add m' (D.Jgrp.neg m)) = D.Jgrp.zero
      rw [zs_add, ← hr, h0]
    have hm' : D.Jgrp.add m xi = m' := by
      show D.Jgrp.add m (D.Jgrp.add m' (D.Jgrp.neg m)) = m'
      rw [D.Jgrp.add_comm m' (D.Jgrp.neg m), ← D.Jgrp.add_assoc, D.Jgrp.add_neg_cancel, D.Jgrp.zero_add]
    rw [fib C D A hA f m e D.baseFiber, fib C D A hA f m' e' D.baseFiber, ← hm',
      tors C D A hA f m xi hxi]
  have hsurj : ∀ p : C.pt D.P, ∃ x : C.pt D.M, C.eval D.det x = p := by
    intro p
    obtain ⟨m, hm⟩ := D.divisible_r (D.shiftInv p)
    exact ⟨D.cover D.baseFiber m, by rw [D.det_cover, hm, D.shift_right]⟩
  refine ⟨hconst, hsurj, D.P_abelian, fun A hA f => ⟨?_, ?_⟩⟩
  · obtain ⟨g, hg⟩ := D.descend_isogeny A hA f (fun m e1 e2 => fib C D A hA f m e1 e2)
      (fun m xi hxi => tors C D A hA f m xi hxi)
    refine ⟨g, C.hom_ext fun x => ?_⟩
    obtain ⟨e, m, rfl⟩ := D.cover_surj x
    rw [C.eval_comp, D.det_cover, hg, fib C D A hA f m D.baseFiber e]
  · intro g1 g2 h1 h2
    refine C.hom_ext fun p => ?_
    obtain ⟨x, rfl⟩ := hsurj p
    rw [← C.eval_comp, ← C.eval_comp, h1, h2]

theorem p2 (C : VarCat) {M1 P1 M2 P2 : C.Obj}
    (phi1 : C.Hom M1 P1) (phi2 : C.Hom M2 P2) (Phi1 : C.Hom M1 M2) :
    IsAlbanese C phi1 → IsAlbanese C phi2 → IsIso C Phi1 →
    (∃ Phi2 : C.Hom P1 P2,
      C.comp Phi2 phi1 = C.comp phi2 Phi1 ∧
      IsIso C Phi2 ∧
      ∀ Phi2' : C.Hom P1 P2, C.comp Phi2' phi1 = C.comp phi2 Phi1 → Phi2' = Phi2) := by
  rintro ⟨hP1, U1⟩ ⟨hP2, U2⟩ ⟨Psi, hPsi1, hPsi2⟩
  obtain ⟨Phi2, hPhi2⟩ := (U1 P2 hP2 (C.comp phi2 Phi1)).1
  obtain ⟨Q, hQ⟩ := (U2 P1 hP1 (C.comp phi1 Psi)).1
  have e1 : ∀ x, C.eval Psi (C.eval Phi1 x) = x := fun x => by
    rw [← C.eval_comp, hPsi1, C.eval_id]
  have e2 : ∀ y, C.eval Phi1 (C.eval Psi y) = y := fun y => by
    rw [← C.eval_comp, hPsi2, C.eval_id]
  refine ⟨Phi2, hPhi2, ⟨Q, ?_, ?_⟩, ?_⟩
  · refine (U1 P1 hP1 phi1).2 _ _ ?_ ?_
    · refine C.hom_ext fun x => ?_
      rw [C.eval_comp, C.eval_comp, ev hPhi2, ev hQ, e1]
    · refine C.hom_ext fun x => ?_
      rw [C.eval_comp, C.eval_id]
  · refine (U2 P2 hP2 phi2).2 _ _ ?_ ?_
    · refine C.hom_ext fun y => ?_
      rw [C.eval_comp, C.eval_comp, ev hQ, ← e2 y, e1, ev hPhi2]
    · refine C.hom_ext fun y => ?_
      rw [C.eval_comp, C.eval_id]
  · intro Phi2' h
    exact (U1 P2 hP2 (C.comp phi2 Phi1)).2 _ _ h hPhi2

abbrev QZ := ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)

abbrev JG : AbelianGrp where
  carrier := QZ
  zero := 0
  add := (· + ·)
  neg := (- ·)
  add_assoc := add_assoc
  zero_add := zero_add
  add_neg_cancel := add_neg_cancel
  add_comm := add_comm

def cpt : ConcreteObj → Type
  | .fiber => Bool
  | .jac => QZ
  | .pic _ => QZ
  | .mod _ => Bool × QZ

def crel : (X : ConcreteObj) → cpt X → cpt X → Prop
  | .fiber => fun _ _ => True
  | .jac => fun a b => a = b
  | .pic _ => fun a b => a = b
  | .mod _ => fun a b => a.2 = b.2

theorem crel_refl : ∀ (X : ConcreteObj) (a : cpt X), crel X a a
  | .fiber, _ => trivial
  | .jac, _ => rfl
  | .pic _, _ => rfl
  | .mod _, _ => rfl

def cAb : ConcreteObj → Prop
  | .jac => True
  | .pic _ => True
  | _ => False

theorem cAb_eq : ∀ (A : ConcreteObj), cAb A → ∀ a b : cpt A, crel A a b → a = b
  | .jac, _, _, _, h => h
  | .pic _, _, _, _, h => h

def CC : VarCat where
  Obj := ConcreteObj
  pt := cpt
  Hom X Y := {f : cpt X → cpt Y // ∀ a b, crel X a b → crel Y (f a) (f b)}
  eval f x := f.1 x
  id _ := ⟨fun x => x, fun _ _ h => h⟩
  comp g f := ⟨fun x => g.1 (f.1 x), fun a b h => g.2 _ _ (f.2 a b h)⟩
  eval_id _ := rfl
  eval_comp _ _ _ := rfl
  hom_ext h := Subtype.ext (funext h)
  IsAbelian := cAb
  IsRatConn X := X = .fiber
  ratConn_to_abelian_const := by
    intro F A hF hA f x y
    subst hF
    exact cAb_eq A hA _ _ (f.2 x y trivial)

theorem zs2 (m : QZ) : (zsmul JG 2 m : QZ) = m + m := by
  show (0 : QZ) + m + m = m + m
  rw [zero_add]

def DD (d : QModZ) : ModuliDetData CC where
  rank := 2
  M := .mod d
  P := .pic d
  F := .fiber
  J := .jac
  P_abelian := trivial
  F_ratConn := rfl
  baseFiber := (false : Bool)
  Jgrp := JG
  J_carrier := rfl
  divisible_r := by
    intro y
    obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine ⟨((q / 2 : ℚ) : QZ), ?_⟩
    rw [zs2, ← QuotientAddGroup.mk_add]
    congr 1
    ring
  shift := fun m => m
  shiftInv := fun p => p
  shift_left _ := rfl
  shift_right _ := rfl
  det := ⟨fun x => (x : Bool × QZ).2, fun _ _ h => h⟩
  cover := fun e m => ((e : Bool), zsmul JG 2 m)
  cover_surj := by
    intro x
    obtain ⟨b, y⟩ := (x : Bool × QZ)
    obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine ⟨b, ((q / 2 : ℚ) : QZ), ?_⟩
    show ((b, zsmul JG 2 ((q / 2 : ℚ) : QZ)) : Bool × QZ) = (b, ((q : ℚ) : QZ))
    rw [zs2, ← QuotientAddGroup.mk_add]
    congr 2
    ring
  det_cover _ _ := rfl
  twistF := fun _ e => e
  cover_torsion := by
    intro e m xi hxi
    show (((e : Bool), zsmul JG 2 (m + xi)) : Bool × QZ) = (e, zsmul JG 2 m)
    have h : xi + xi = 0 := by rw [← zs2]; exact hxi
    rw [zs2, zs2]
    congr 1
    calc m + xi + (m + xi) = m + m + (xi + xi) := by abel
      _ = m + m := by rw [h, add_zero]
  slice_hom m := ⟨⟨fun e => ((e : Bool), zsmul JG 2 m), fun _ _ _ => rfl⟩, fun _ => rfl⟩
  descend_isogeny := by
    intro A hA f _ _
    refine ⟨⟨fun p => f.1 ((false, p) : Bool × QZ), ?_⟩, fun _ => rfl⟩
    intro a b h
    have hab : a = b := h
    subst hab
    exact crel_refl _ _

def PO : ProdObj → Type
  | .base => Unit
  | .total => Bool

def PC : VarCat where
  Obj := ProdObj
  pt := PO
  Hom X Y := PO X → PO Y
  eval f x := f x
  id _ := fun x => x
  comp g f := fun x => g (f x)
  eval_id _ := rfl
  eval_comp _ _ _ := rfl
  hom_ext h := funext h
  IsAbelian _ := True
  IsRatConn _ := False
  ratConn_to_abelian_const := fun h => h.elim

end OMA.P_mo_503893

open OMA.P_mo_503893 in
theorem OMA.solution : type_of% @OMA.S_mo_503893.main := by
  refine ⟨fun C D => p1 C D, fun C _ _ _ _ phi1 phi2 Phi1 => p2 C phi1 phi2 Phi1, ?_, ?_⟩
  · intro C M P1 P2 phi1 phi2 h1 h2
    have hid : IsIso C (C.id M) := ⟨C.id M, C.hom_ext fun x => by simp [C.eval_comp, C.eval_id],
      C.hom_ext fun x => by simp [C.eval_comp, C.eval_id]⟩
    obtain ⟨Phi, hPhi, hiso, huniq⟩ := p2 C phi1 phi2 (C.id M) h1 h2 hid
    have hc : C.comp phi2 (C.id M) = phi2 := C.hom_ext fun x => by
      rw [C.eval_comp, C.eval_id]
    rw [hc] at hPhi huniq
    exact ⟨Phi, hPhi, hiso, huniq⟩
  · refine ⟨⟨CC, rfl, ⟨1 / 3, by norm_num, by norm_num⟩, ⟨1 / 5, by norm_num, by norm_num⟩,
      DD _, DD _, ?_, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, (p1 CC _).2.2, (p1 CC _).2.2⟩,
      ⟨PC, rfl, fun _ => (), trivial, ?_⟩⟩
    · intro h
      have := congrArg QModZ.val h
      norm_num at this
    · refine ⟨((1 / 2 : ℚ) : QZ), ?_, ?_⟩
      · show ((1 / 2 : ℚ) : QZ) ≠ 0
        rw [Ne, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
        rintro ⟨k, hk⟩
        simp only [zsmul_eq_mul, mul_one] at hk
        have h2 : (k : ℚ) * 2 = 1 := by rw [hk]; norm_num
        have h3 : k * 2 = 1 := by exact_mod_cast h2
        omega
      · show (zsmul JG 2 ((1 / 2 : ℚ) : QZ) : QZ) = (0 : QZ)
        rw [zs2, ← QuotientAddGroup.mk_add, QuotientAddGroup.eq_zero_iff,
          AddSubgroup.mem_zmultiples_iff]
        exact ⟨1, by norm_num⟩
    · refine ⟨((false, 0) : Bool × QZ), ((true, 0) : Bool × QZ), ?_, rfl⟩
      intro h
      have := congrArg Prod.fst h
      exact Bool.false_ne_true this
    · exact ⟨⟨fun x => x, fun _ _ h => h⟩, ⟨fun x => x, fun _ _ h => h⟩, rfl, rfl⟩
    · rintro ⟨_, U⟩
      obtain ⟨g, hg⟩ := (U ProdObj.total trivial (PC.id ProdObj.total)).1
      have h1 : g () = true := congrFun hg true
      have h2 : g () = false := congrFun hg false
      rw [h1] at h2
      exact Bool.noConfusion h2
