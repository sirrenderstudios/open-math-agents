-- Upstream: statements/mo-323635.lean (declaration OMA.S_mo_323635.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_323635
import Mathlib

namespace OMA.P323635
open OMA.S_mo_323635

theorem hzE (n k : ℕ) (hk : k % 2 = 0) (x : ZMod n) :
    ((hochschildZ n).d k).toFun x = (0 : ZMod n) := by
  simp [hochschildZ, hk, zmodAb]

theorem hzO (n k : ℕ) (hk : k % 2 ≠ 0) (x : ZMod n) :
    ((hochschildZ n).d k).toFun x = x := by
  simp [hochschildZ, hk]
  exact rfl

theorem hqE (p q : ℤ) (n k : ℕ) (hk : k % 2 = 0) (x : ZMod n × ZMod n) :
    ((hochschildQuad p q n).d k).toFun x = ((0 : ZMod n), (0 : ZMod n)) := by
  simp [hochschildQuad, hk, zmodSqAb]

theorem hqO (p q : ℤ) (n k : ℕ) (hk : k % 2 ≠ 0) (x : ZMod n × ZMod n) :
    ((hochschildQuad p q n).d k).toFun x = (quadDerivMul p q n).toFun x := by
  simp [hochschildQuad, hk]

theorem part1 (n : ℕ) : Homology0Iso (hochschildZ n) (zmodAb n) ∧
    ∀ k : ℕ, IsExactAt (hochschildZ n) k := by
  refine ⟨⟨⟨fun z => z, fun _ _ => rfl⟩, fun h => ⟨h, rfl⟩, fun z => ?_⟩, fun k x hx => ?_⟩
  · constructor
    · intro h
      exact ⟨z, (hzE n 0 rfl z).trans h.symm⟩
    · rintro ⟨b, hb⟩
      exact hb.symm.trans (hzE n 0 rfl b)
  · by_cases hk : k % 2 = 0
    · exact ⟨x, hzO n (k + 1) (by omega) x⟩
    · exact ⟨(0 : ZMod n), (hzE n (k + 1) (by omega) 0).trans ((hzO n k hk x).symm.trans hx).symm⟩

theorem kerU (p q : ℤ) (x : ℤ × ℤ × ℤ × ℤ) (h : (quadEnvMulU p q).toFun x = (0, 0, 0, 0)) :
    ∃ y : ℤ × ℤ × ℤ × ℤ, (quadEnvMulV p q).toFun y = x := by
  obtain ⟨x1, x2, x3, x4⟩ := x
  have h2 : x1 - p * x2 + q * x4 = 0 := congrArg (fun t => t.2.1) h
  have h4 : -x2 + x3 = 0 := congrArg (fun t => t.2.2.2) h
  refine ⟨(x2, x4, 0, 0), Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))⟩
  · show p * x2 - q * x4 - q * 0 = x1
    linear_combination (-1 : ℤ) * h2
  · show x2 - q * 0 = x2
    ring
  · show x2 - q * 0 = x3
    linear_combination (-1 : ℤ) * h4
  · show x4 + 0 - p * 0 = x4
    ring

theorem kerV (p q : ℤ) (x : ℤ × ℤ × ℤ × ℤ) (h : (quadEnvMulV p q).toFun x = (0, 0, 0, 0)) :
    ∃ y : ℤ × ℤ × ℤ × ℤ, (quadEnvMulU p q).toFun y = x := by
  obtain ⟨x1, x2, x3, x4⟩ := x
  have h2 : x1 - q * x4 = 0 := congrArg (fun t => t.2.1) h
  have h4 : x2 + x3 - p * x4 = 0 := congrArg (fun t => t.2.2.2) h
  refine ⟨(x2, 0, x4, 0), Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))⟩
  · show -q * 0 + q * x4 = x1
    linear_combination (-1 : ℤ) * h2
  · show x2 - p * 0 + q * 0 = x2
    ring
  · show -x2 + p * x4 - q * 0 = x3
    linear_combination (-1 : ℤ) * h4
  · show -0 + x4 = x4
    ring

theorem kerMu (p q : ℤ) (x : ℤ × ℤ × ℤ × ℤ) (h : (quadEnvMu p q).toFun x = (0, 0)) :
    ∃ y : ℤ × ℤ × ℤ × ℤ, (quadEnvMulU p q).toFun y = x := by
  obtain ⟨x1, x2, x3, x4⟩ := x
  have h1 : x1 - q * x4 = 0 := congrArg (fun t => t.1) h
  have h2 : x2 + x3 - p * x4 = 0 := congrArg (fun t => t.2) h
  refine ⟨(x2, 0, x4, 0), Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))⟩
  · show -q * 0 + q * x4 = x1
    linear_combination (-1 : ℤ) * h1
  · show x2 - p * 0 + q * 0 = x2
    ring
  · show -x2 + p * x4 - q * 0 = x3
    linear_combination (-1 : ℤ) * h2
  · show -0 + x4 = x4
    ring

theorem qf1 (p q : ℤ) (m : ℕ) (x : ℤ × ℤ × ℤ × ℤ) :
    ((quadFreeRes p q).d (m + 1)).toFun x =
      (if m % 2 = 0 then quadEnvMulU p q else quadEnvMulV p q).toFun x := rfl

theorem part2 (p q : ℤ) :
    (∀ y : quadRingAb.Carrier, ∃ x : quadEnvAb.Carrier, (quadEnvMu p q).toFun x = y) ∧
      ∀ k : ℕ, IsExactAt (quadFreeRes p q) k := by
  refine ⟨fun y => ⟨(y.1, y.2, 0, 0), ?_⟩, fun k => ?_⟩
  · simp only [quadEnvMu]
    apply Prod.ext <;> simp
  · cases k with
    | zero =>
      intro x hx
      obtain ⟨y, hy⟩ := kerMu p q x hx
      exact ⟨y, (qf1 p q 0 y).trans hy⟩
    | succ m =>
      intro x hx
      by_cases hm : m % 2 = 0
      · have hx' := (qf1 p q m x).symm.trans hx
        rw [if_pos hm] at hx'
        obtain ⟨y, hy⟩ := kerU p q x hx'
        refine ⟨y, (qf1 p q (m + 1) y).trans ?_⟩
        rw [if_neg (by omega)]
        exact hy
      · have hx' := (qf1 p q m x).symm.trans hx
        rw [if_neg hm] at hx'
        obtain ⟨y, hy⟩ := kerV p q x hx'
        refine ⟨y, (qf1 p q (m + 1) y).trans ?_⟩
        rw [if_pos (by omega)]
        exact hy

theorem dsq (p q : ℤ) (n : ℕ) (w : ZMod n × ZMod n) :
    (quadDerivMul p q n).toFun ((quadDerivMul p q n).toFun w) =
      (((p ^ 2 - 4 * q : ℤ) : ZMod n) * w.1, ((p ^ 2 - 4 * q : ℤ) : ZMod n) * w.2) := by
  simp only [quadDerivMul]
  apply Prod.ext <;> push_cast <;> ring

theorem h0q (p q : ℤ) (n : ℕ) : Homology0Iso (hochschildQuad p q n) (zmodSqAb n) := by
  refine ⟨⟨fun z => z, fun _ _ => rfl⟩, fun h => ⟨h, rfl⟩, fun z => ?_⟩
  constructor
  · intro h
    exact ⟨z, (hqE p q n 0 rfl z).trans h.symm⟩
  · rintro ⟨b, hb⟩
    exact hb.symm.trans (hqE p q n 0 rfl b)

theorem exU (p q : ℤ) (n : ℕ) (u : ZMod n)
    (hu : u * ((p ^ 2 - 4 * q : ℤ) : ZMod n) = 1) (k : ℕ) :
    IsExactAt (hochschildQuad p q n) k := by
  intro x hx
  obtain ⟨x1, x2⟩ := x
  by_cases hk : k % 2 = 0
  · refine ⟨(quadDerivMul p q n).toFun (u * x1, u * x2), ?_⟩
    refine (hqO p q n (k + 1) (by omega) _).trans ?_
    rw [dsq]
    apply Prod.ext
    · show ((p ^ 2 - 4 * q : ℤ) : ZMod n) * (u * x1) = x1
      linear_combination x1 * hu
    · show ((p ^ 2 - 4 * q : ℤ) : ZMod n) * (u * x2) = x2
      linear_combination x2 * hu
  · refine ⟨((0 : ZMod n), (0 : ZMod n)), ?_⟩
    refine (hqE p q n (k + 1) (by omega) _).trans ?_
    have hx' : (quadDerivMul p q n).toFun (x1, x2) = ((0 : ZMod n), (0 : ZMod n)) :=
      (hqO p q n k hk _).symm.trans hx
    have dz : (quadDerivMul p q n).toFun ((0 : ZMod n), (0 : ZMod n)) =
        ((0 : ZMod n), (0 : ZMod n)) := by
      simp only [quadDerivMul]
      apply Prod.ext <;> simp
    have h2 := dsq p q n (x1, x2)
    rw [hx', dz] at h2
    have e1 : (0 : ZMod n) = ((p ^ 2 - 4 * q : ℤ) : ZMod n) * x1 := congrArg Prod.fst h2
    have e2 : (0 : ZMod n) = ((p ^ 2 - 4 * q : ℤ) : ZMod n) * x2 := congrArg Prod.snd h2
    apply Prod.ext
    · show (0 : ZMod n) = x1
      linear_combination u * e1 + x1 * hu
    · show (0 : ZMod n) = x2
      linear_combination u * e2 + x2 * hu

theorem unitOfGcd (d : ℤ) (n : ℕ) (h : Int.gcd d n = 1) : ∃ u : ZMod n, u * (d : ZMod n) = 1 := by
  have e := Int.gcd_eq_gcd_ab d n
  rw [h] at e
  have e2 := congrArg (Int.cast : ℤ → ZMod n) e
  push_cast [ZMod.natCast_self, zero_mul, add_zero] at e2
  exact ⟨(d.gcdA n : ZMod n), by rw [mul_comm]; exact e2.symm⟩

theorem half (n : ℕ) [NeZero n] (h2 : 2 ∣ n) (x : ZMod n)
    (hx : ZMod.castHom h2 (ZMod 2) x = 0) : ∃ c : ZMod n, x = 2 * c := by
  have e : x = ((x.val : ℕ) : ZMod n) := (ZMod.natCast_zmod_val x).symm
  rw [e, map_natCast, ZMod.natCast_eq_zero_iff] at hx
  obtain ⟨c, hc⟩ := hx
  exact ⟨c, by rw [e, hc]; push_cast; ring⟩

def fz {n : ℕ} (a : ZMod n) : ZMod 2 := if a = 0 then 0 else 1

theorem twoTors (m : ℕ) (hm : 0 < m) (a : ZMod (2 * m)) (h : 2 * a = 0) :
    a = 0 ∨ a = (m : ZMod (2 * m)) := by
  have : NeZero (2 * m) := ⟨by omega⟩
  have e : a = ((a.val : ℕ) : ZMod (2 * m)) := (ZMod.natCast_zmod_val a).symm
  have hv := ZMod.val_lt a
  rw [e] at h
  have h3 : ((2 * a.val : ℕ) : ZMod (2 * m)) = 0 := by push_cast; exact h
  rw [ZMod.natCast_eq_zero_iff] at h3
  obtain ⟨t, ht⟩ := Nat.dvd_of_mul_dvd_mul_left (by norm_num : 0 < 2) h3
  have tl : t < 2 := by
    by_contra hc
    push Not at hc
    have := Nat.mul_le_mul_left m hc
    omega
  interval_cases t
  · left; rw [e, ht]; simp
  · right; rw [e, ht]; simp

theorem fz0 {n : ℕ} (a : ZMod n) : fz a = 0 ↔ a = 0 := by
  unfold fz
  split_ifs with h
  · simp [h]
  · simp only [h, iff_false]
    decide

theorem fzm (m : ℕ) (hm : 0 < m) : fz ((m : ZMod (2 * m))) = 1 := by
  unfold fz
  rw [if_neg]
  rw [ZMod.natCast_eq_zero_iff]
  intro hd
  have := Nat.le_of_dvd hm hd
  omega

theorem fzadd (m : ℕ) (hm : 0 < m) (a b : ZMod (2 * m)) (ha : 2 * a = 0) (hb : 2 * b = 0) :
    fz (a + b) = fz a + fz b := by
  have mm : (m : ZMod (2 * m)) + m = 0 := by
    rw [← Nat.cast_add, ZMod.natCast_eq_zero_iff]; exact ⟨1, by ring⟩
  rcases twoTors m hm a ha with rfl | rfl <;> rcases twoTors m hm b hb with rfl | rfl
  · simp [fz]
  · rw [zero_add, fzm m hm]; simp [fz]
  · rw [add_zero, fzm m hm]; simp [fz]
  · rw [mm, fzm m hm]; simp [fz]; decide

theorem exElem (m : ℕ) (hm : 0 < m) (t : ZMod 2) :
    ∃ a : ZMod (2 * m), 2 * a = 0 ∧ fz a = t := by
  have m2 : 2 * (m : ZMod (2 * m)) = 0 := by
    have := ZMod.natCast_self (2 * m)
    push_cast at this
    exact this
  fin_cases t
  · exact ⟨0, by simp, by simp [fz]; exact rfl⟩
  · exact ⟨m, m2, fzm m hm⟩

theorem evenPart (m : ℕ) (hm : 0 < m) (k : ℕ) :
    HomologySuccIso (hochschildQuad 0 1 (2 * m)) k (zmodSqAb 2) := by
  have : NeZero (2 * m) := ⟨by omega⟩
  have h2 : 2 ∣ 2 * m := ⟨m, rfl⟩
  have dD : ∀ w : ZMod (2 * m) × ZMod (2 * m),
      (quadDerivMul 0 1 (2 * m)).toFun w = (-(2 * w.2), 2 * w.1) := by
    intro w
    simp only [quadDerivMul]
    apply Prod.ext <;> push_cast <;> ring
  by_cases hk : k % 2 = 0
  · refine ⟨fun z => (ZMod.castHom h2 (ZMod 2) z.1, ZMod.castHom h2 (ZMod 2) z.2), ?_, ?_, ?_⟩
    · intro x y _ _
      obtain ⟨x1, x2⟩ := x
      obtain ⟨y1, y2⟩ := y
      show (ZMod.castHom h2 (ZMod 2) (x1 + y1), ZMod.castHom h2 (ZMod 2) (x2 + y2)) =
        (ZMod.castHom h2 (ZMod 2) x1 + ZMod.castHom h2 (ZMod 2) y1,
          ZMod.castHom h2 (ZMod 2) x2 + ZMod.castHom h2 (ZMod 2) y2)
      rw [map_add, map_add]
    · intro h
      obtain ⟨h1, h3⟩ := h
      refine ⟨(((h1.val : ℕ) : ZMod (2 * m)), ((h3.val : ℕ) : ZMod (2 * m))), ?_, ?_⟩
      · exact hqE 0 1 (2 * m) k hk _
      · show (ZMod.castHom h2 (ZMod 2) ((h1.val : ℕ) : ZMod (2 * m)),
          ZMod.castHom h2 (ZMod 2) ((h3.val : ℕ) : ZMod (2 * m))) = (h1, h3)
        rw [map_natCast, map_natCast, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    · intro z _
      obtain ⟨z1, z2⟩ := z
      constructor
      · intro hz
        have hz' : ZMod.castHom h2 (ZMod 2) z1 = 0 ∧ ZMod.castHom h2 (ZMod 2) z2 = 0 :=
          Prod.mk.injEq _ _ _ _ ▸ hz
        obtain ⟨c1, rfl⟩ := half (2 * m) h2 z1 hz'.1
        obtain ⟨c2, rfl⟩ := half (2 * m) h2 z2 hz'.2
        refine ⟨(c2, -c1), (hqO 0 1 (2 * m) (k + 1) (by omega) _).trans ?_⟩
        rw [dD]
        apply Prod.ext
        · show -(2 * -c1) = 2 * c1
          ring
        · rfl
      · rintro ⟨b, hb⟩
        have hb' := (hqO 0 1 (2 * m) (k + 1) (by omega) _).symm.trans hb
        have hb'' := (dD b).symm.trans hb'
        rw [← hb'']
        have t2 : (2 : ZMod 2) = 0 := rfl
        show (ZMod.castHom h2 (ZMod 2) (-(2 * b.2)), ZMod.castHom h2 (ZMod 2) (2 * b.1)) =
          ((0 : ZMod 2), (0 : ZMod 2))
        simp only [map_neg, map_mul, map_ofNat, t2, zero_mul, neg_zero]
  · refine ⟨fun z => (fz z.1, fz z.2), ?_, ?_, ?_⟩
    · intro x y hx hy
      obtain ⟨x1, x2⟩ := x
      obtain ⟨y1, y2⟩ := y
      have hx' : (-(2 * x2), 2 * x1) = ((0 : ZMod (2 * m)), (0 : ZMod (2 * m))) :=
        (dD _).symm.trans ((hqO 0 1 (2 * m) k hk _).symm.trans hx)
      have hy' : (-(2 * y2), 2 * y1) = ((0 : ZMod (2 * m)), (0 : ZMod (2 * m))) :=
        (dD _).symm.trans ((hqO 0 1 (2 * m) k hk _).symm.trans hy)
      have ex1 : 2 * x1 = 0 := congrArg Prod.snd hx'
      have ey1 : 2 * y1 = 0 := congrArg Prod.snd hy'
      have ex2 : 2 * x2 = 0 := neg_eq_zero.mp (congrArg Prod.fst hx')
      have ey2 : 2 * y2 = 0 := neg_eq_zero.mp (congrArg Prod.fst hy')
      show (fz (x1 + y1), fz (x2 + y2)) = (fz x1 + fz y1, fz x2 + fz y2)
      rw [fzadd m hm x1 y1 ex1 ey1, fzadd m hm x2 y2 ex2 ey2]
    · intro h
      obtain ⟨h1, h3⟩ := h
      obtain ⟨a1, ea1, fa1⟩ := exElem m hm h1
      obtain ⟨a3, ea3, fa3⟩ := exElem m hm h3
      refine ⟨(a1, a3), ?_, ?_⟩
      · refine (hqO 0 1 (2 * m) k hk _).trans ?_
        rw [dD]
        show (-(2 * a3), 2 * a1) = ((0 : ZMod (2 * m)), (0 : ZMod (2 * m)))
        rw [ea3, ea1, neg_zero]
      · show (fz a1, fz a3) = (h1, h3)
        rw [fa1, fa3]
    · intro z _
      obtain ⟨z1, z2⟩ := z
      have e : ∀ b : ZMod (2 * m) × ZMod (2 * m),
          ((hochschildQuad 0 1 (2 * m)).d (k + 1)).toFun b = ((0 : ZMod (2 * m)), (0 : ZMod (2 * m))) :=
        fun b => hqE 0 1 (2 * m) (k + 1) (by omega) b
      show (fz z1, fz z2) = ((0 : ZMod 2), (0 : ZMod 2)) ↔
        ∃ b : ZMod (2 * m) × ZMod (2 * m), ((hochschildQuad 0 1 (2 * m)).d (k + 1)).toFun b = (z1, z2)
      constructor
      · intro hz
        have a1 : z1 = 0 := (fz0 z1).mp (congrArg Prod.fst hz)
        have a2 : z2 = 0 := (fz0 z2).mp (congrArg Prod.snd hz)
        exact ⟨((0 : ZMod (2 * m)), (0 : ZMod (2 * m))), (e _).trans (by rw [a1, a2])⟩
      · rintro ⟨c, hc⟩
        have hc' := (e c).symm.trans hc
        have a1 : z1 = 0 := (congrArg Prod.fst hc').symm
        have a2 : z2 = 0 := (congrArg Prod.snd hc').symm
        rw [a1, a2, (fz0 (0 : ZMod (2 * m))).mpr rfl]

end OMA.P323635


theorem OMA.solution : type_of% @OMA.S_mo_323635.main := by
  refine ⟨fun n _ => OMA.P323635.part1 n, OMA.P323635.part2,
    fun p q n _ => ⟨OMA.P323635.h0q p q n, fun hg => ?_⟩, fun n hn => ⟨fun ho => ?_, fun he => ?_⟩⟩
  · obtain ⟨u, hu⟩ := OMA.P323635.unitOfGcd _ n hg
    exact OMA.P323635.exU p q n u hu
  · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 1 := ⟨n / 2, by omega⟩
    have hn' : ((2 * m + 1 : ℕ) : ZMod (2 * m + 1)) = 0 := ZMod.natCast_self _
    push_cast at hn'
    refine OMA.P323635.exU 0 1 (2 * m + 1) (-((m : ZMod (2 * m + 1)) + 1) ^ 2) ?_
    push_cast
    linear_combination (2 * (m : ZMod (2 * m + 1)) + 3) * hn'
  · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
    exact OMA.P323635.evenPart m (by omega)
