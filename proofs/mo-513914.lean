-- Upstream: statements/mo-513914.lean (declaration OMA.S_mo_513914.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_513914
import Mathlib

open OMA.S_mo_513914

namespace SB513914

lemma mext {F : Type} {X Y : Mat2 F} (h1 : X.a11 = Y.a11) (h2 : X.a12 = Y.a12)
    (h3 : X.a21 = Y.a21) (h4 : X.a22 = Y.a22) : X = Y := by
  cases X; cases Y; simp_all

lemma sext {F : Type} [Field F] {A B : SL2 F} (h : A.mat = B.mat) : A = B := by
  obtain ⟨m, _⟩ := A; obtain ⟨n, _⟩ := B; cases h; rfl

lemma detphi {F : Type} [Field F] (A B : SL2 F) (X : Mat2 F) :
    det2 (phiAction A B X) = det2 X := by
  obtain ⟨⟨a1, a2, a3, a4⟩, hA⟩ := A
  obtain ⟨⟨b1, b2, b3, b4⟩, hB⟩ := B
  obtain ⟨x1, x2, x3, x4⟩ := X
  simp only [det2] at hA hB
  simp only [det2, phiAction, matMul, matTrans]
  linear_combination (x1 * x4 - x2 * x3) * (b1 * b4 - b2 * b3) * hA + (x1 * x4 - x2 * x3) * hB

lemma ginv1 (G : Grp) : G.inv G.one = G.one := by
  calc G.inv G.one = G.mul (G.inv G.one) G.one := (G.mul_one _).symm
    _ = G.one := G.inv_mul _

theorem part1 (F : Type) [Field F] :
      (∀ (A B : SL2 F) (X : Mat2 F), det2 (phiAction A B X) = det2 X) ∧
      (∀ (A₁ A₂ B₁ B₂ : SL2 F) (X : Mat2 F),
        phiAction (sl2Mul A₁ A₂) (sl2Mul B₁ B₂) X = phiAction A₁ B₁ (phiAction A₂ B₂ X)) ∧
      (∀ (X : Mat2 F), phiAction (sl2One F) (sl2One F) X = X) ∧
      (∀ (A B : SL2 F),
        (∀ X : Mat2 F, phiAction A B X = X) ↔
        ((A = sl2One F ∧ B = sl2One F) ∨ (A = sl2NegOne F ∧ B = sl2NegOne F))) := by
  refine ⟨detphi, ?_, ?_, ?_⟩
  · intro A₁ A₂ B₁ B₂ X
    apply mext <;> simp only [phiAction, sl2Mul, matMul, matTrans] <;> ring
  · intro X
    apply mext <;> simp only [phiAction, sl2One, matOne, matMul, matTrans] <;> ring
  · rintro ⟨⟨a1, a2, a3, a4⟩, hA⟩ ⟨⟨b1, b2, b3, b4⟩, hB⟩
    simp only [det2] at hA hB
    constructor
    · intro h
      have e11 : a1 * b1 = 1 := by
        have := congrArg Mat2.a11 (h ⟨1, 0, 0, 0⟩)
        simp only [phiAction, matMul, matTrans] at this; linear_combination this
      have e12 : a1 * b3 = 0 := by
        have := congrArg Mat2.a12 (h ⟨1, 0, 0, 0⟩)
        simp only [phiAction, matMul, matTrans] at this; linear_combination this
      have e21 : a3 * b1 = 0 := by
        have := congrArg Mat2.a21 (h ⟨1, 0, 0, 0⟩)
        simp only [phiAction, matMul, matTrans] at this; linear_combination this
      have f11 : a1 * b2 = 0 := by
        have := congrArg Mat2.a11 (h ⟨0, 1, 0, 0⟩)
        simp only [phiAction, matMul, matTrans] at this; linear_combination this
      have f12 : a1 * b4 = 1 := by
        have := congrArg Mat2.a12 (h ⟨0, 1, 0, 0⟩)
        simp only [phiAction, matMul, matTrans] at this; linear_combination this
      have g11 : a2 * b1 = 0 := by
        have := congrArg Mat2.a11 (h ⟨0, 0, 1, 0⟩)
        simp only [phiAction, matMul, matTrans] at this; linear_combination this
      have g21 : a4 * b1 = 1 := by
        have := congrArg Mat2.a21 (h ⟨0, 0, 1, 0⟩)
        simp only [phiAction, matMul, matTrans] at this; linear_combination this
      have ha1 : a1 ≠ 0 := left_ne_zero_of_mul_eq_one e11
      have hb1 : b1 ≠ 0 := right_ne_zero_of_mul_eq_one e11
      have hb3 : b3 = 0 := (mul_eq_zero.mp e12).resolve_left ha1
      have ha3 : a3 = 0 := (mul_eq_zero.mp e21).resolve_right hb1
      have hb2 : b2 = 0 := (mul_eq_zero.mp f11).resolve_left ha1
      have ha2 : a2 = 0 := (mul_eq_zero.mp g11).resolve_right hb1
      subst hb3 ha3 hb2 ha2
      have ha4 : a4 = a1 := by
        have : (a4 - a1) * b1 = 0 := by linear_combination g21 - e11
        linear_combination (mul_eq_zero.mp this).resolve_right hb1
      subst ha4
      have hsq : a4 * a4 = 1 := by linear_combination hA
      have hb1' : b1 = a4 := by
        have : a4 * (b1 - a4) = 0 := by linear_combination e11 - hsq
        linear_combination (mul_eq_zero.mp this).resolve_left ha1
      have hb4' : b4 = a4 := by
        have : a4 * (b4 - a4) = 0 := by linear_combination f12 - hsq
        linear_combination (mul_eq_zero.mp this).resolve_left ha1
      subst hb1' hb4'
      rcases mul_self_eq_one_iff.mp hsq with h1 | h1 <;> subst h1
      · left; constructor <;> apply sext <;> apply mext <;> simp [sl2One, matOne]
      · right; constructor <;> apply sext <;> apply mext <;> simp [sl2NegOne, matNeg, matOne]
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) X <;> rw [h1, h2] <;> apply mext <;>
        simp only [phiAction, sl2One, sl2NegOne, matMul, matTrans, matOne, matNeg] <;> ring

theorem part2 (F : Type) [Field F] :
      (∀ (X : Mat2 F), det2 (matTrans X) = det2 X) ∧
      (∀ (X : Mat2 F), matTrans (matTrans X) = X) ∧
      (∀ (A B : SL2 F) (X : Mat2 F),
        matTrans (phiAction A B (matTrans X)) = phiAction B A X) ∧
      (∀ (A B : SL2 F) (X : Mat2 F),
        det2 (phiAction A B X) = 0 ↔ det2 X = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X; simp only [det2, matTrans]; ring
  · intro X; rfl
  · intro A B X
    apply mext <;> simp only [phiAction, matMul, matTrans] <;> ring
  · intro A B X; rw [detphi]

theorem part4 (G₁ G₂ : Grp) (H : SubdirectProd G₁ G₂) :
      IsNormalSubgrp G₁ (fun g₁ => H.mem g₁ G₂.one) ∧
      IsNormalSubgrp G₂ (fun g₂ => H.mem G₁.one g₂) ∧
      (∀ {g₁ g₁' : G₁.carrier} {g₂ g₂' : G₂.carrier},
        H.mem g₁ g₂ → H.mem g₁' g₂' →
        (H.mem (G₁.mul (G₁.inv g₁) g₁') G₂.one ↔ H.mem G₁.one (G₂.mul (G₂.inv g₂) g₂'))) ∧
      (∀ {g₁ h₁ : G₁.carrier} {g₂ h₂ : G₂.carrier},
        H.mem g₁ g₂ →
        H.mem (G₁.mul (G₁.inv g₁) h₁) G₂.one →
        H.mem G₁.one (G₂.mul (G₂.inv g₂) h₂) →
        H.mem h₁ h₂) := by
  refine ⟨⟨H.one_mem, ?_, ?_, ?_⟩, ⟨H.one_mem, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro a b ha hb; have := H.mul_mem ha hb; rwa [G₂.one_mul] at this
  · intro a ha; have := H.inv_mem ha; rwa [ginv1] at this
  · intro g n hn
    obtain ⟨g2, hg⟩ := H.surj_left g
    have := H.mul_mem (H.mul_mem hg hn) (H.inv_mem hg)
    rwa [G₂.mul_one, G₂.mul_inv] at this
  · intro a b ha hb; have := H.mul_mem ha hb; rwa [G₁.one_mul] at this
  · intro a ha; have := H.inv_mem ha; rwa [ginv1] at this
  · intro g n hn
    obtain ⟨g1, hg⟩ := H.surj_right g
    have := H.mul_mem (H.mul_mem hg hn) (H.inv_mem hg)
    rwa [G₁.mul_one, G₁.mul_inv] at this
  · intro g₁ g₁' g₂ g₂' h h'
    have P := H.mul_mem (H.inv_mem h) h'
    constructor
    · intro hk
      have Q := H.mul_mem (H.inv_mem hk) P
      rwa [G₁.inv_mul, ginv1, G₂.one_mul] at Q
    · intro hk
      have Q := H.mul_mem P (H.inv_mem hk)
      rwa [ginv1, G₁.mul_one, G₂.mul_inv] at Q
  · intro g₁ h₁ g₂ h₂ h k1 k2
    have Q := H.mul_mem (H.mul_mem h k1) k2
    rwa [G₁.mul_one, G₂.mul_one, ← G₁.mul_assoc, G₁.mul_inv, G₁.one_mul, ← G₂.mul_assoc,
      G₂.mul_inv, G₂.one_mul] at Q

end SB513914

theorem SB513914.part3 (F : Type) [Field F] :
      (∀ (A B : SL2 F),
        (∃ c : F, c ≠ 0 ∧ phiAction A B (matE11 F) = matSmul c (matE11 F)) ↔
        (IsUpperTri A.mat ∧ IsUpperTri B.mat)) ∧
      (∀ X : Mat2 F, InWL X → det2 X = 0) ∧
      (∀ X : Mat2 F, InWR X → det2 X = 0) ∧
      (∀ X : Mat2 F, InWR X ↔ InWL (matTrans X)) ∧
      (∀ (A B : SL2 F),
        (∀ X : Mat2 F, InWL X → InWL (phiAction A B X)) ↔ IsUpperTri A.mat) ∧
      (∀ (A B : SL2 F),
        (∀ X : Mat2 F, InWR X → InWR (phiAction A B X)) ↔ IsUpperTri B.mat) ∧
      (∀ (A B : SL2 F),
        (∃ c : F, c ≠ 0 ∧ phiAction A B (matOne F) = matSmul c (matOne F)) ↔
        (matMul A.mat (matTrans B.mat) = matOne F ∨
         matMul A.mat (matTrans B.mat) = matNeg (matOne F))) ∧
      (∀ (X₁ X₂ : Mat2 F),
        IsDiag X₁ → IsAntiDiag X₂ → det2 (matAdd X₁ X₂) = det2 X₁ + det2 X₂) ∧
      (∀ (A B : SL2 F) (X : Mat2 F),
        ((IsDiag A.mat ∧ IsDiag B.mat) ∨ (IsAntiDiag A.mat ∧ IsAntiDiag B.mat)) →
        (IsDiag X → IsDiag (phiAction A B X)) ∧
        (IsAntiDiag X → IsAntiDiag (phiAction A B X))) ∧
      (∀ (A B : SL2 F) (X : Mat2 F),
        ((IsDiag A.mat ∧ IsAntiDiag B.mat) ∨ (IsAntiDiag A.mat ∧ IsDiag B.mat)) →
        (IsDiag X → IsAntiDiag (phiAction A B X)) ∧
        (IsAntiDiag X → IsDiag (phiAction A B X))) := by
  refine ⟨?_, ?_, ?_, fun X => Iff.rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨⟨a1, a2, a3, a4⟩, hA⟩ ⟨⟨b1, b2, b3, b4⟩, hB⟩
    simp only [det2] at hA hB
    simp only [IsUpperTri, phiAction, matMul, matTrans, matE11, matSmul, Mat2.mk.injEq]
    constructor
    · rintro ⟨c, hc, e1, e2, e3, _⟩
      have q1 : a1 * b1 = c := by linear_combination e1
      have q2 : a1 * b3 = 0 := by linear_combination e2
      have q3 : a3 * b1 = 0 := by linear_combination e3
      have ha1 : a1 ≠ 0 := by rintro rfl; exact hc (by rw [← q1]; ring)
      have hb1 : b1 ≠ 0 := by rintro rfl; exact hc (by rw [← q1]; ring)
      exact ⟨(mul_eq_zero.mp q3).resolve_right hb1, (mul_eq_zero.mp q2).resolve_left ha1⟩
    · rintro ⟨rfl, rfl⟩
      have ha1 : a1 ≠ 0 := by rintro rfl; norm_num at hA
      have hb1 : b1 ≠ 0 := by rintro rfl; norm_num at hB
      exact ⟨a1 * b1, mul_ne_zero ha1 hb1, by ring, by ring, by ring, by ring⟩
  · intro X h; obtain ⟨h3, h4⟩ := h; simp only [det2]; rw [h3, h4]; ring
  · intro X h; obtain ⟨h2, h4⟩ := h; simp only [det2]; rw [h2, h4]; ring
  · rintro ⟨⟨a1, a2, a3, a4⟩, hA⟩ ⟨⟨b1, b2, b3, b4⟩, hB⟩
    simp only [det2] at hA hB
    simp only [IsUpperTri]
    constructor
    · intro h
      have u := h ⟨1, 0, 0, 0⟩ ⟨rfl, rfl⟩
      have v := h ⟨0, 1, 0, 0⟩ ⟨rfl, rfl⟩
      simp only [InWL, phiAction, matMul, matTrans] at u v
      linear_combination (-a3) * hB + b4 * u.1 - b2 * u.2
    · intro h3 X hX
      obtain ⟨hx3, hx4⟩ := hX
      simp only [InWL, phiAction, matMul, matTrans]
      rw [h3, hx3, hx4]; constructor <;> ring
  · rintro ⟨⟨a1, a2, a3, a4⟩, hA⟩ ⟨⟨b1, b2, b3, b4⟩, hB⟩
    simp only [det2] at hA hB
    simp only [IsUpperTri]
    constructor
    · intro h
      have u := h ⟨1, 0, 0, 0⟩ ⟨rfl, rfl⟩
      simp only [InWR, phiAction, matMul, matTrans] at u
      linear_combination (-b3) * hA + a4 * u.1 - a2 * u.2
    · intro h3 X hX
      obtain ⟨hx2, hx4⟩ := hX
      simp only [InWR, phiAction, matMul, matTrans]
      rw [h3, hx2, hx4]; constructor <;> ring
  · rintro ⟨⟨a1, a2, a3, a4⟩, hA⟩ ⟨⟨b1, b2, b3, b4⟩, hB⟩
    simp only [det2] at hA hB
    simp only [phiAction, matMul, matTrans, matOne, matSmul, matNeg, Mat2.mk.injEq]
    constructor
    · rintro ⟨c, hc, e1, e2, e3, e4⟩
      have hc2 : c * c = 1 := by
        linear_combination (-(a3 * b3 + a4 * b4)) * e1 + (a3 * b1 + a4 * b2) * e2 - c * e4 +
          (b1 * b4 - b2 * b3) * hA + hB
      rcases mul_self_eq_one_iff.mp hc2 with rfl | rfl
      · left; refine ⟨?_, ?_, ?_, ?_⟩
        · linear_combination e1
        · linear_combination e2
        · linear_combination e3
        · linear_combination e4
      · right; refine ⟨?_, ?_, ?_, ?_⟩
        · linear_combination e1
        · linear_combination e2
        · linear_combination e3
        · linear_combination e4
    · rintro (⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3, e4⟩)
      · refine ⟨1, one_ne_zero, ?_, ?_, ?_, ?_⟩
        · linear_combination e1
        · linear_combination e2
        · linear_combination e3
        · linear_combination e4
      · refine ⟨-1, by norm_num, ?_, ?_, ?_, ?_⟩
        · linear_combination e1
        · linear_combination e2
        · linear_combination e3
        · linear_combination e4
  · intro X Y hX hY
    obtain ⟨h2, h3⟩ := hX
    obtain ⟨k1, k4⟩ := hY
    simp only [det2, matAdd]; rw [h2, h3, k1, k4]; ring
  · rintro A B X (⟨⟨ha2, ha3⟩, ⟨hb2, hb3⟩⟩ | ⟨⟨ha1, ha4⟩, ⟨hb1, hb4⟩⟩) <;> constructor <;>
      rintro ⟨hx, hy⟩ <;>
      simp only [IsDiag, IsAntiDiag, phiAction, matMul, matTrans] <;>
      simp only [*, mul_zero, zero_mul, add_zero, zero_add, and_self]
  · rintro A B X (⟨⟨ha2, ha3⟩, ⟨hb1, hb4⟩⟩ | ⟨⟨ha1, ha4⟩, ⟨hb2, hb3⟩⟩) <;> constructor <;>
      rintro ⟨hx, hy⟩ <;>
      simp only [IsDiag, IsAntiDiag, phiAction, matMul, matTrans] <;>
      simp only [*, mul_zero, zero_mul, add_zero, zero_add, and_self]

theorem OMA.solution : type_of% @OMA.S_mo_513914.main :=
  ⟨SB513914.part1, SB513914.part2, SB513914.part3, SB513914.part4⟩
