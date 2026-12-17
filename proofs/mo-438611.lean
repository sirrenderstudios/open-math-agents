-- Upstream: statements/mo-438611.lean (declaration OMA.S_mo_438611.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_438611
import Mathlib

open OMA.S_mo_438611

namespace OMA.P_mo_438611

theorem add_right_neg' (G : AbGroup) (x : G.carrier) : G.add x (G.neg x) = G.zero := by
  rw [G.add_comm]; exact G.add_left_neg x

theorem eq_of_sub (G : AbGroup) {x y : G.carrier} (h : G.add x (G.neg y) = G.zero) : x = y := by
  calc x = G.add x (G.add (G.neg y) y) := by rw [G.add_left_neg, G.add_zero]
    _ = G.add (G.add x (G.neg y)) y := (G.add_assoc _ _ _).symm
    _ = y := by rw [h, G.zero_add]

theorem eq_neg (G : AbGroup) {a b : G.carrier} (h : G.add a b = G.zero) : a = G.neg b := by
  calc a = G.add a (G.add b (G.neg b)) := by rw [add_right_neg', G.add_zero]
    _ = G.add (G.add a b) (G.neg b) := (G.add_assoc _ _ _).symm
    _ = G.neg b := by rw [h, G.zero_add]

theorem sub_add (G : AbGroup) (y z : G.carrier) : G.add (G.add y (G.neg z)) z = y := by
  rw [G.add_assoc, G.add_left_neg, G.add_zero]

theorem neg_zero' (G : AbGroup) : G.neg G.zero = G.zero := by
  have := G.add_left_neg G.zero
  rw [G.add_zero] at this
  exact this

theorem add4 (G : AbGroup) (a b c d : G.carrier) :
    G.add (G.add a b) (G.add c d) = G.add (G.add a c) (G.add b d) := by
  rw [G.add_assoc, ← G.add_assoc b, G.add_comm b c, G.add_assoc c, ← G.add_assoc]

def compHom {A B C : AbGroup} (g : AbHom B C) (f : AbHom A B) : AbHom A C where
  toFun := fun x => g.toFun (f.toFun x)
  map_add := by intro x y; rw [f.map_add, g.map_add]
  map_zero := by rw [f.map_zero, g.map_zero]
  map_neg := by intro x; rw [f.map_neg, g.map_neg]

def idHom (A : AbGroup) : AbHom A A where
  toFun := fun x => x
  map_add := fun _ _ => rfl
  map_zero := rfl
  map_neg := fun _ => rfl

theorem five {A1 A2 A3 A4 A5 B1 B2 B3 B4 B5 : AbGroup}
    (a1 : AbHom A1 A2) (a2 : AbHom A2 A3) (a3 : AbHom A3 A4) (a4 : AbHom A4 A5)
    (b1 : AbHom B1 B2) (b2 : AbHom B2 B3) (b3 : AbHom B3 B4) (b4 : AbHom B4 B5)
    (f1 : AbHom A1 B1) (f2 : AbHom A2 B2) (f3 : AbHom A3 B3) (f4 : AbHom A4 B4)
    (f5 : AbHom A5 B5)
    (c1 : ∀ x, f2.toFun (a1.toFun x) = b1.toFun (f1.toFun x))
    (c2 : ∀ x, f3.toFun (a2.toFun x) = b2.toFun (f2.toFun x))
    (c3 : ∀ x, f4.toFun (a3.toFun x) = b3.toFun (f3.toFun x))
    (c4 : ∀ x, f5.toFun (a4.toFun x) = b4.toFun (f4.toFun x))
    (eA2 : ExactAt a1 a2) (eA3 : ExactAt a2 a3) (eA4 : ExactAt a3 a4)
    (eB2 : ExactAt b1 b2) (eB3 : ExactAt b2 b3) (eB4 : ExactAt b3 b4)
    (s1 : ∀ y, ∃ x, f1.toFun x = y) (h2 : IsBijective f2.toFun) (h4 : IsBijective f4.toFun)
    (i5 : ∀ x y, f5.toFun x = f5.toFun y → x = y) : IsBijective f3.toFun := by
  constructor
  · intro x y hxy
    apply eq_of_sub A3
    have hf3 : f3.toFun (A3.add x (A3.neg y)) = B3.zero := by
      rw [f3.map_add, f3.map_neg, hxy, add_right_neg']
    have ha3 : a3.toFun (A3.add x (A3.neg y)) = A4.zero := by
      apply h4.1
      rw [c3, hf3, b3.map_zero, f4.map_zero]
    obtain ⟨w, hw⟩ := eA3.2 _ ha3
    have hb2 : b2.toFun (f2.toFun w) = B3.zero := by rw [← c2, hw, hf3]
    obtain ⟨v, hv⟩ := eB2.2 _ hb2
    obtain ⟨u, hu⟩ := s1 v
    have hau : a1.toFun u = w := by
      apply h2.1
      rw [c1, hu, hv]
    rw [← hw, ← hau]
    exact eA2.1 u
  · intro y
    obtain ⟨x4, hx4⟩ := h4.2 (b3.toFun y)
    have ha4 : a4.toFun x4 = A5.zero := by
      apply i5
      rw [c4, hx4, eB4.1 y, f5.map_zero]
    obtain ⟨x3, hx3⟩ := eA4.2 x4 ha4
    have hb3 : b3.toFun (B3.add y (B3.neg (f3.toFun x3))) = B4.zero := by
      rw [b3.map_add, b3.map_neg, ← c3, hx3, hx4, add_right_neg']
    obtain ⟨w2, hw2⟩ := eB3.2 _ hb3
    obtain ⟨v2, hv2⟩ := h2.2 w2
    refine ⟨A3.add (a2.toFun v2) x3, ?_⟩
    rw [f3.map_add, c2, hv2, hw2, sub_add]

def piHom {r : Nat} {A B : Fin (r + 1) → AbGroup} (f : ∀ k, AbHom (A k) (B k)) :
    AbHom (FinDirectSum r A) (FinDirectSum r B) where
  toFun := fun x k => (f k).toFun (x k)
  map_add := by intro x y; funext k; exact (f k).map_add _ _
  map_zero := by funext k; exact (f k).map_zero
  map_neg := by intro x; funext k; exact (f k).map_neg _

theorem piExact {r : Nat} {A B C : Fin (r + 1) → AbGroup} (f : ∀ k, AbHom (A k) (B k))
    (g : ∀ k, AbHom (B k) (C k)) (h : ∀ k, ExactAt (f k) (g k)) :
    ExactAt (piHom f) (piHom g) := by
  refine ⟨fun a => funext fun k => (h k).1 (a k), fun b hb => ?_⟩
  choose a ha using fun k => (h k).2 (b k) (congrFun hb k)
  exact ⟨a, funext ha⟩

theorem fs_add (B : AbGroup) : ∀ (m : Nat) (u v : Fin m → B.carrier),
    finSumAux B m (fun i => B.add (u i) (v i)) = B.add (finSumAux B m u) (finSumAux B m v)
  | 0, _, _ => by simp only [finSumAux]; rw [B.zero_add]
  | m + 1, u, v => by
    simp only [finSumAux]
    rw [fs_add B m, add4]

theorem fs_zero (B : AbGroup) : ∀ (m : Nat), finSumAux B m (fun _ => B.zero) = B.zero
  | 0 => rfl
  | m + 1 => by simp only [finSumAux]; rw [fs_zero B m, B.zero_add]

theorem fs_hom {B C : AbGroup} (g : AbHom B C) : ∀ (m : Nat) (v : Fin m → B.carrier),
    g.toFun (finSumAux B m v) = finSumAux C m (fun i => g.toFun (v i))
  | 0, _ => g.map_zero
  | m + 1, v => by
    simp only [finSumAux]
    rw [g.map_add, fs_hom g m]

def sumHom (r : Nat) (A : Fin (r + 1) → AbGroup) (B : AbGroup)
    (f : (k : Fin (r + 1)) → AbHom (A k) B) : AbHom (FinDirectSum r A) B where
  toFun := sumMap r A B f
  map_add := by
    intro x y
    unfold sumMap
    rw [← fs_add]
    congr 1
    funext k
    exact (f k).map_add _ _
  map_zero := by
    unfold sumMap
    rw [← fs_zero B (r + 1)]
    congr 1
    funext k
    exact (f k).map_zero
  map_neg := by
    intro x
    apply eq_neg
    unfold sumMap
    rw [← fs_add, ← fs_zero B (r + 1)]
    congr 1
    funext k
    rw [← (f k).map_add, ← (f k).map_zero]
    exact congrArg (f k).toFun ((A k).add_left_neg (x k))

def castHom (G : Int → AbGroup) {a b : Int} (h : a = b) : AbHom (G a) (G b) := by
  subst h; exact idHom _

theorem castHom_eq (G : Int → AbGroup) {a b : Int} (h : a = b)
    (e : (G a).carrier = (G b).carrier) (x : (G a).carrier) :
    (castHom G h).toFun x = cast e x := by
  subst h; rfl

theorem castHom_ss (G : Int → AbGroup) {a b : Int} (h : a = b) (x : (G a).carrier) :
    (castHom G h.symm).toFun ((castHom G h).toFun x) = x := by
  subst h; rfl

theorem castHom_ss' (G : Int → AbGroup) {a b : Int} (h : a = b) (x : (G b).carrier) :
    (castHom G h).toFun ((castHom G h.symm).toFun x) = x := by
  subst h; rfl

theorem castHom_nat (G G' : Int → AbGroup) (F : ∀ i, AbHom (G i) (G' i)) {a b : Int}
    (h : a = b) (x : (G a).carrier) :
    (castHom G' h).toFun ((F a).toFun x) = (F b).toFun ((castHom G h).toFun x) := by
  subst h; rfl

theorem part1 (r : Nat) (P : ProjectiveBundleDeligneData r) (n p : Int) :
    IsBijective (delignePBFMap P n p) := by
  have hk : ∀ k : Fin (r + 1), (n - 1) - 2 * (k.val : Int) = (n - 2 * (k.val : Int)) - 1 :=
    fun k => by omega
  let a1 := piHom (fun k : Fin (r + 1) =>
    P.base.beta ((n - 1) - 2 * (k.val : Int)) (p - (k.val : Int)))
  let a2 := piHom (fun k : Fin (r + 1) =>
    compHom (P.base.delta (n - 2 * (k.val : Int)) (p - (k.val : Int)))
      (castHom (fun i => P.base.H_dR i (p - (k.val : Int))) (hk k)))
  let a3 := piHom (fun k : Fin (r + 1) =>
    P.base.alpha (n - 2 * (k.val : Int)) (p - (k.val : Int)))
  let a4 := piHom (fun k : Fin (r + 1) =>
    P.base.beta (n - 2 * (k.val : Int)) (p - (k.val : Int)))
  have := five a1 a2 a3 a4 (P.bundle.beta (n - 1) p) (P.bundle.delta n p)
    (P.bundle.alpha n p) (P.bundle.beta n p) (sumHom r _ _ (P.psi_B (n - 1) p)) (sumHom r _ _ (P.psi_dR (n - 1) p)) (sumHom r _ _ (P.psi_D n p)) (sumHom r _ _ (P.psi_B n p)) (sumHom r _ _ (P.psi_dR n p)) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (P.bundle.exact_at_dR n p) (P.bundle.exact_at_D n p) (P.bundle.exact_at_B n p)
    (P.betti_pbf (n - 1) p).2 (P.dR_pbf (n - 1) p) (P.betti_pbf n p) (P.dR_pbf n p).1
  · exact this
  · intro x
    rw [show (sumHom r _ _ (P.psi_B (n - 1) p)).toFun x =
      finSumAux _ (r + 1) (fun k => (P.psi_B (n - 1) p k).toFun (x k)) from rfl, fs_hom]
    exact congrArg (finSumAux _ (r + 1)) (funext (fun k => (P.comm_beta (n - 1) p k (x k)).symm))
  · intro x
    rw [show (sumHom r _ _ (P.psi_dR (n - 1) p)).toFun x =
      finSumAux _ (r + 1) (fun k => (P.psi_dR (n - 1) p k).toFun (x k)) from rfl, fs_hom]
    rw [show (sumHom r _ _ (P.psi_D n p)).toFun (a2.toFun x) = finSumAux _ (r + 1)
      (fun k => (P.psi_D n p k).toFun ((P.base.delta (n - 2 * (k.val : Int))
        (p - (k.val : Int))).toFun ((castHom (fun i => P.base.H_dR i (p - (k.val : Int)))
          (hk k)).toFun (x k)))) from rfl]
    refine congrArg (finSumAux (P.bundle.H_D n p) (r + 1)) (funext fun k => ?_)
    rw [P.comm_delta n p k (x k)]
    congr 2
    exact castHom_eq _ _ _ _
  · intro x
    rw [show (sumHom r _ _ (P.psi_D n p)).toFun x =
      finSumAux _ (r + 1) (fun k => (P.psi_D n p k).toFun (x k)) from rfl, fs_hom]
    exact congrArg (finSumAux _ (r + 1)) (funext (fun k => (P.comm_alpha n p k (x k)).symm))
  · intro x
    rw [show (sumHom r _ _ (P.psi_B n p)).toFun x =
      finSumAux _ (r + 1) (fun k => (P.psi_B n p k).toFun (x k)) from rfl, fs_hom]
    exact congrArg (finSumAux _ (r + 1)) (funext (fun k => (P.comm_beta n p k (x k)).symm))
  · refine ⟨fun x => funext fun k => ?_, fun b hb => ?_⟩
    · have e := castHom_nat (fun i => P.base.H_B i (p - (k.val : Int)))
        (fun i => P.base.H_dR i (p - (k.val : Int)))
        (fun i => P.base.beta i (p - (k.val : Int))) (hk k) (x k)
      have h0 := (P.base.exact_at_dR (n - 2 * (k.val : Int)) (p - (k.val : Int))).1
        ((castHom (fun i => P.base.H_B i (p - (k.val : Int))) (hk k)).toFun (x k))
      change (P.base.delta (n - 2 * (k.val : Int)) (p - (k.val : Int))).toFun
        ((castHom (fun i => P.base.H_dR i (p - (k.val : Int))) (hk k)).toFun
          ((P.base.beta ((n - 1) - 2 * (k.val : Int)) (p - (k.val : Int))).toFun (x k))) = _
      rw [e]
      exact h0
    · have hb' : ∀ k, (P.base.delta (n - 2 * (k.val : Int)) (p - (k.val : Int))).toFun
          ((castHom (fun i => P.base.H_dR i (p - (k.val : Int))) (hk k)).toFun (b k)) =
          (P.base.H_D (n - 2 * (k.val : Int)) (p - (k.val : Int))).zero :=
        fun k => congrFun hb k
      choose w hw using fun k => (P.base.exact_at_dR _ _).2 _ (hb' k)
      refine ⟨fun k => (castHom (fun i => P.base.H_B i (p - (k.val : Int))) (hk k).symm).toFun
        (w k), funext fun k => ?_⟩
      change (P.base.beta ((n - 1) - 2 * (k.val : Int)) (p - (k.val : Int))).toFun
        ((castHom (fun i => P.base.H_B i (p - (k.val : Int))) (hk k).symm).toFun (w k)) = b k
      rw [← castHom_nat (fun i => P.base.H_B i (p - (k.val : Int)))
        (fun i => P.base.H_dR i (p - (k.val : Int)))
        (fun i => P.base.beta i (p - (k.val : Int))), hw k, castHom_ss]
  · refine ⟨fun x => funext fun k => ?_, fun b hb => ?_⟩
    · exact (P.base.exact_at_D _ _).1 _
    · choose w hw using fun k => (P.base.exact_at_D _ _).2 _ (congrFun hb k)
      refine ⟨fun k => (castHom (fun i => P.base.H_dR i (p - (k.val : Int))) (hk k).symm).toFun
        (w k), funext fun k => ?_⟩
      change (P.base.delta (n - 2 * (k.val : Int)) (p - (k.val : Int))).toFun
        ((castHom (fun i => P.base.H_dR i (p - (k.val : Int))) (hk k)).toFun
          ((castHom (fun i => P.base.H_dR i (p - (k.val : Int))) (hk k).symm).toFun (w k))) = b k
      rw [castHom_ss', hw k]
  · exact piExact _ _ (fun k => P.base.exact_at_B _ _)

/-! Witness. -/

abbrev intAb : AbGroup :=
  { carrier := Int
    zero := 0
    add := fun a b => a + b
    neg := fun a => -a
    add_assoc := Int.add_assoc
    zero_add := Int.zero_add
    add_zero := Int.add_zero
    add_left_neg := Int.add_left_neg
    add_comm := Int.add_comm }

def unitAb : AbGroup where
  carrier := Unit
  zero := ()
  add := fun _ _ => ()
  neg := fun _ => ()
  add_assoc := fun _ _ _ => rfl
  zero_add := fun _ => rfl
  add_zero := fun _ => rfl
  add_left_neg := fun _ => rfl
  add_comm := fun _ _ => rfl

def zeroHom (A B : AbGroup) : AbHom A B where
  toFun := fun _ => B.zero
  map_add := fun _ _ => (B.zero_add _).symm
  map_zero := rfl
  map_neg := fun _ => (neg_zero' B).symm

def sys (V : AbGroup) : DeligneCohomologySystem where
  H_B := fun _ _ => V
  H_dR := fun _ _ => unitAb
  H_D := fun _ _ => V
  beta := fun _ _ => zeroHom _ _
  delta := fun _ _ => zeroHom _ _
  alpha := fun _ _ => idHom _
  exact_at_dR := fun _ _ => ⟨fun _ => rfl, fun _ _ => ⟨V.zero, rfl⟩⟩
  exact_at_D := fun _ _ => ⟨fun _ => rfl, fun _ hb => ⟨(), hb.symm⟩⟩
  exact_at_B := fun _ _ => ⟨fun _ => rfl, fun b _ => ⟨b, rfl⟩⟩

def V (r : Nat) : AbGroup := FinDirectSum r (fun _ => intAb)

def incl (r : Nat) (k : Fin (r + 1)) : AbHom intAb (V r) where
  toFun := fun x j => if j = k then (x : Int) else (0 : Int)
  map_add := by
    intro x y; funext j
    change (if j = k then (x : Int) + (y : Int) else (0 : Int)) =
      (if j = k then (x : Int) else 0) + (if j = k then (y : Int) else 0)
    split_ifs <;> simp
  map_zero := by
    funext j
    change (if j = k then (0 : Int) else 0) = (0 : Int)
    split_ifs <;> rfl
  map_neg := by
    intro x; funext j
    change (if j = k then -(x : Int) else (0 : Int)) = -(if j = k then (x : Int) else 0)
    split_ifs <;> simp

theorem fs_int : ∀ (m : Nat) (v : Fin m → Int), finSumAux intAb m v = ∑ i, v i
  | 0, _ => rfl
  | m + 1, v => by
    rw [Fin.sum_univ_castSucc, ← fs_int m]
    rfl

theorem fs_pt (r : Nat) : ∀ (m : Nat) (v : Fin m → (V r).carrier) (j : Fin (r + 1)),
    finSumAux (V r) m v j = finSumAux intAb m (fun i => v i j)
  | 0, _, _ => rfl
  | m + 1, v, j => by
    have := fs_pt r m (fun i => v ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) j
    exact congrArg (fun t => intAb.add t (v ⟨m, Nat.lt_succ_self m⟩ j)) this

theorem sum_single (r : Nat) (y : Fin (r + 1) → Int) (j : Fin (r + 1)) :
    ∑ i, (if j = i then y i else 0) = y j := by
  rw [Finset.sum_eq_single j (fun b _ hb => if_neg (Ne.symm hb))
    (fun h => absurd (Finset.mem_univ j) h)]
  exact if_pos rfl

theorem sum_incl (r : Nat) (x : (FinDirectSum r (fun _ => intAb)).carrier) :
    sumMap r (fun _ => intAb) (V r) (incl r) x = x := by
  funext j
  unfold sumMap
  rw [fs_pt]
  refine (fs_int _ _).trans ?_
  exact sum_single r x j

def witness (r : Nat) : ProjectiveBundleDeligneData r where
  base := sys intAb
  bundle := sys (V r)
  psi_B := fun _ _ k => incl r k
  psi_dR := fun _ _ _ => zeroHom _ _
  psi_D := fun _ _ k => incl r k
  comm_beta := fun _ _ _ _ => rfl
  comm_delta := by
    intro n p k x
    funext j
    show (0 : Int) = if j = k then 0 else 0
    split_ifs <;> rfl
  comm_alpha := fun _ _ _ _ => rfl
  betti_pbf := by
    intro n p
    refine ⟨fun x y hxy => ?_, fun y => ⟨y, sum_incl r y⟩⟩
    have h1 := sum_incl r x
    have h2 := sum_incl r y
    exact h1.symm.trans (hxy.trans h2)
  dR_pbf := by
    intro n p
    exact ⟨fun _ _ _ => funext fun _ => rfl, fun _ => ⟨fun _ => (), rfl⟩⟩

end OMA.P_mo_438611

open OMA.P_mo_438611 in
theorem OMA.solution : type_of% @OMA.S_mo_438611.main := by
  refine ⟨fun r P n p => ⟨⟨sumHom r _ _ (P.psi_D n p), rfl⟩, part1 r P n p⟩,
    fun r P n => part1 r P n n, fun r => ⟨witness r, fun k => ⟨fun _ => (1 : Int), ?_⟩⟩⟩
  intro h
  have := congrFun h k
  change (1 : Int) = 0 at this
  omega
