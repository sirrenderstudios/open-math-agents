-- Upstream: statements/mo-321546.lean (declaration OMA.S_mo_321546.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_321546
import Mathlib

namespace OMA.P321546
open OMA.S_mo_321546

theorem inv_inv' {G : Type} (gG : Grp G) (g : G) : gG.inv (gG.inv g) = g := by
  have h1 := gG.mul_assoc (gG.inv (gG.inv g)) (gG.inv g) g
  rw [gG.inv_mul, gG.inv_mul, gG.one_mul, gG.mul_one] at h1
  exact h1.symm

theorem mem_le {G : Type} {gG : Grp G} (S : NormalDescSystem gG) {i j : Nat} (hij : i ≤ j)
    {h : G} (hm : S.mem j h) : S.mem i h := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  clear hij
  induction d generalizing h with
  | zero => exact hm
  | succ d ih => exact ih (S.desc (i + d) hm)

section Gen
variable (D : SeqDirSys)

def adv (s : Sigma D.obj) (d : Nat) : Sigma D.obj := ⟨s.1 + d, iterStep D s.1 d s.2⟩

def stepS (s : Sigma D.obj) : Sigma D.obj := ⟨s.1 + 1, D.step s.1 s.2⟩

theorem adv_succ (s : Sigma D.obj) (d : Nat) : adv D s (d + 1) = stepS D (adv D s d) := rfl

theorem adv_add (s : Sigma D.obj) (a b : Nat) : adv D (adv D s a) b = adv D s (a + b) := by
  induction b with
  | zero => rfl
  | succ b ih => rw [adv_succ, ih]; rfl

theorem trans_sig (i j : Nat) (h : i ≤ j) (x : D.obj i) :
    (⟨j, trans D i j h x⟩ : Sigma D.obj) = adv D ⟨i, x⟩ (j - i) := by
  have key : ∀ (k : Nat) (e : i + (j - i) = k),
      (⟨k, (e ▸ iterStep D i (j - i) x : D.obj k)⟩ : Sigma D.obj) = adv D ⟨i, x⟩ (j - i) := by
    intro k e; subst e; rfl
  exact key j _

def R' (a b : Sigma D.obj) : Prop := ∃ d e, adv D a d = adv D b e

theorem sig_val {k : Nat} {u v : D.obj k} (h : (⟨k, u⟩ : Sigma D.obj) = ⟨k, v⟩) : u = v :=
  eq_of_heq (Sigma.ext_iff.mp h).2

theorem rel_to (a b : Sigma D.obj) (h : ColimRel D a b) : R' D a b := by
  obtain ⟨k, ha, hb, hk⟩ := h
  refine ⟨k - a.1, k - b.1, ?_⟩
  have h1 := trans_sig D a.1 k ha a.2
  have h2 := trans_sig D b.1 k hb b.2
  rw [hk] at h1
  exact h1.symm.trans h2

theorem rel_of (a b : Sigma D.obj) (h : R' D a b) : ColimRel D a b := by
  obtain ⟨d, e, h⟩ := h
  have hk : a.1 + d = b.1 + e := congrArg Sigma.fst h
  refine ⟨a.1 + d, Nat.le_add_right _ _, by omega, ?_⟩
  apply sig_val D
  rw [trans_sig, trans_sig]
  have e1 : a.1 + d - a.1 = d := by omega
  have e2 : a.1 + d - b.1 = e := by omega
  rw [e1, e2]; exact h

theorem R'_trans {a b c : Sigma D.obj} (h1 : R' D a b) (h2 : R' D b c) : R' D a c := by
  obtain ⟨d, e, h1⟩ := h1
  obtain ⟨e', f, h2⟩ := h2
  refine ⟨d + e', f + e, ?_⟩
  rw [← adv_add D a d e', h1, adv_add D b e e', Nat.add_comm e e', ← adv_add D b e' e, h2,
    adv_add D c f e]

theorem mk_adv (s : Sigma D.obj) (d : Nat) :
    Quot.mk (ColimRel D) (adv D s d) = Quot.mk (ColimRel D) s :=
  Quot.sound (rel_of D _ _ ⟨0, d, rfl⟩)

theorem eqv_R' {a b : Sigma D.obj} (h : Relation.EqvGen (ColimRel D) a b) : R' D a b := by
  induction h with
  | rel x y hxy => exact rel_to D x y hxy
  | refl x => exact ⟨0, 0, rfl⟩
  | symm x y _ ih => obtain ⟨d, e, h⟩ := ih; exact ⟨e, d, h.symm⟩
  | trans x y z _ _ ih1 ih2 => exact R'_trans D ih1 ih2

theorem mk_eq {a b : Sigma D.obj} (h : Quot.mk (ColimRel D) a = Quot.mk (ColimRel D) b) :
    R' D a b := eqv_R' D (Quot.eqvGen_exact h)

theorem lift_ok {β : Sort _} (F : Sigma D.obj → β) (hF : ∀ s d, F (adv D s d) = F s) :
    ∀ a b, ColimRel D a b → F a = F b := by
  intro a b h
  obtain ⟨d, e, h⟩ := rel_to D a b h
  rw [← hF a d, h, hF]

end Gen

section Sub
variable (D : SeqDirSys) (φ : CofinalSeq)

theorem fn_mono {i j : Nat} (h : i ≤ j) : φ.fn i ≤ φ.fn j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction d with
  | zero => exact le_refl _
  | succ d ih => exact le_trans ih (φ.mono (i + d))

def emb (s : Sigma (subDirSys D φ).obj) : Sigma D.obj := ⟨φ.fn s.1, s.2⟩

theorem emb_step (s : Sigma (subDirSys D φ).obj) :
    emb D φ (stepS _ s) = adv D (emb D φ s) (φ.fn (s.1 + 1) - φ.fn s.1) :=
  trans_sig D _ _ (φ.mono s.1) s.2

theorem emb_adv (s : Sigma (subDirSys D φ).obj) (d : Nat) :
    emb D φ (adv _ s d) = adv D (emb D φ s) (φ.fn (s.1 + d) - φ.fn s.1) := by
  induction d with
  | zero =>
    show emb D φ s = adv D (emb D φ s) (φ.fn s.1 - φ.fn s.1)
    rw [Nat.sub_self]; rfl
  | succ d ih =>
    rw [adv_succ, emb_step, ih, adv_add]
    congr 1
    have h1 := fn_mono φ (Nat.le_add_right s.1 d)
    have h2 := φ.mono (s.1 + d)
    show φ.fn (s.1 + d) - φ.fn s.1 + (φ.fn (s.1 + d + 1) - φ.fn (s.1 + d)) =
      φ.fn (s.1 + d + 1) - φ.fn s.1
    omega

theorem emb_quot {s t : Sigma (subDirSys D φ).obj}
    (h : Quot.mk (ColimRel D) (emb D φ s) = Quot.mk (ColimRel D) (emb D φ t)) :
    Quot.mk (ColimRel (subDirSys D φ)) s = Quot.mk (ColimRel (subDirSys D φ)) t := by
  obtain ⟨d, e, h⟩ := mk_eq D h
  have hk : φ.fn s.1 + d = φ.fn t.1 + e := congrArg Sigma.fst h
  obtain ⟨J, hJ⟩ : ∃ J, J = s.1 + t.1 + φ.cofinalIdx (φ.fn s.1 + d) := ⟨_, rfl⟩
  have hJ1 : φ.fn s.1 + d ≤ φ.fn J := le_trans (φ.cofinal_le _) (fn_mono φ (by omega))
  have hJs : φ.fn s.1 ≤ φ.fn J := fn_mono φ (by omega)
  have hsJ : s.1 + (J - s.1) = J := by omega
  have htJ : t.1 + (J - t.1) = J := by omega
  have E : emb D φ (adv _ s (J - s.1)) = emb D φ (adv _ t (J - t.1)) := by
    rw [emb_adv, emb_adv, hsJ, htJ]
    have q1 : φ.fn J - φ.fn s.1 = d + (φ.fn J - φ.fn s.1 - d) := by omega
    have q2 : φ.fn J - φ.fn t.1 = e + (φ.fn J - φ.fn s.1 - d) := by omega
    rw [q1, q2, ← adv_add D (emb D φ s) d, ← adv_add D (emb D φ t) e, h]
  have ST : adv _ s (J - s.1) = adv _ t (J - t.1) :=
    Sigma.ext (by show s.1 + (J - s.1) = t.1 + (J - t.1); omega) (Sigma.ext_iff.mp E).2
  exact (mk_adv _ s _).symm.trans ((congrArg _ ST).trans (mk_adv _ t _))

def pull (a : Sigma D.obj) : Sigma (subDirSys D φ).obj :=
  ⟨φ.cofinalIdx a.1, trans D a.1 (φ.fn (φ.cofinalIdx a.1)) (φ.cofinal_le a.1) a.2⟩

theorem mk_emb_pull (a : Sigma D.obj) :
    Quot.mk (ColimRel D) (emb D φ (pull D φ a)) = Quot.mk (ColimRel D) a := by
  have : emb D φ (pull D φ a) = adv D a (φ.fn (φ.cofinalIdx a.1) - a.1) :=
    trans_sig D a.1 _ (φ.cofinal_le a.1) a.2
  rw [this]; exact mk_adv D a _

end Sub

section MulP
variable {M : Type} (ab : AbGrp M) (p : Nat)

theorem iter_mulP (i d : Nat) (x : M) :
    iterStep (mulPDirSys ab p) i d x = iterFn (nsmul ab p) d x := by
  induction d with
  | zero => rfl
  | succ d ih =>
    show nsmul ab p (iterStep (mulPDirSys ab p) i d x) = _
    rw [ih]; rfl

theorem iterFn_comm {X : Type} (f : X → X) (d : Nat) (x : X) :
    iterFn f d (f x) = f (iterFn f d x) := by
  induction d with
  | zero => rfl
  | succ d ih => show f (iterFn f d (f x)) = _; rw [ih]; rfl

theorem sigC {u v : Nat} {x y : M} :
    (⟨u, x⟩ : Sigma (mulPDirSys ab p).obj) = ⟨v, y⟩ ↔ u = v ∧ x = y := by
  constructor
  · intro h; exact ⟨congrArg Sigma.fst h, @eq_of_heq M x y (Sigma.ext_iff.mp h).2⟩
  · rintro ⟨rfl, rfl⟩; rfl

theorem advC (i d : Nat) (x : M) :
    adv (mulPDirSys ab p) ⟨i, x⟩ d = ⟨i + d, iterFn (nsmul ab p) d x⟩ := by
  exact congrArg (fun y : M => (⟨i + d, y⟩ : Sigma (mulPDirSys ab p).obj)) (iter_mulP ab p i d x)

theorem iterStep_comm (i d : Nat) (x : M) :
    iterStep (mulPDirSys ab p) i d (nsmul ab p x) = nsmul ab p (iterStep (mulPDirSys ab p) i d x) := by
  exact (iter_mulP ab p i d (nsmul ab p x)).trans ((iterFn_comm _ d x).trans
    (congrArg (nsmul ab p) (iter_mulP ab p i d x).symm))

theorem mkC (i d : Nat) (x : M) :
    Quot.mk (ColimRel (mulPDirSys ab p)) (⟨i, x⟩ : Sigma (mulPDirSys ab p).obj) =
      Quot.mk (ColimRel (mulPDirSys ab p))
        (⟨i + d, iterFn (nsmul ab p) d x⟩ : Sigma (mulPDirSys ab p).obj) := by
  have := mk_adv (mulPDirSys ab p) ⟨i, x⟩ d
  rw [advC] at this
  exact this.symm

theorem allEq (hp : ∀ m, nsmul ab p m = ab.zero) (x y : Colim (mulPDirSys ab p)) : x = y := by
  have key : ∀ z : Colim (mulPDirSys ab p), z = colimIn (mulPDirSys ab p) 0 ab.zero := by
    intro z
    obtain ⟨⟨i, m⟩, rfl⟩ := Quot.exists_rep (r := ColimRel (mulPDirSys ab p)) z
    show Quot.mk (ColimRel (mulPDirSys ab p)) (⟨i, m⟩ : Sigma (mulPDirSys ab p).obj) =
      Quot.mk _ (⟨0, ab.zero⟩ : Sigma (mulPDirSys ab p).obj)
    refine (mkC ab p i 1 m).trans (Eq.trans ?_ (mkC ab p 0 (i + 1) ab.zero).symm)
    congr 1
    apply (sigC ab p).mpr
    refine ⟨by omega, ?_⟩
    show nsmul ab p m = nsmul ab p (iterFn (nsmul ab p) i ab.zero)
    exact (hp m).trans (hp _).symm
  rw [key x, key y]

theorem inj0 (hinj : ∀ a b, nsmul ab p a = nsmul ab p b → a = b) (m1 m2 : M)
    (h : colimIn (mulPDirSys ab p) 0 m1 = colimIn (mulPDirSys ab p) 0 m2) : m1 = m2 := by
  have iterInj : ∀ d (a b : M), iterFn (nsmul ab p) d a = iterFn (nsmul ab p) d b → a = b := by
    intro d; induction d with
    | zero => intro a b h; exact h
    | succ d ih => intro a b h; exact ih a b (hinj _ _ h)
  obtain ⟨d, e, h⟩ := mk_eq (mulPDirSys ab p) (a := ⟨0, m1⟩) (b := ⟨0, m2⟩) h
  rw [advC, advC] at h
  obtain ⟨h1, h2⟩ := (sigC ab p).mp h
  have : d = e := by omega
  subst this
  exact iterInj d _ _ h2

def mP : Colim (mulPDirSys ab p) → Colim (mulPDirSys ab p) :=
  Quot.lift (fun s => Quot.mk (ColimRel (mulPDirSys ab p))
      (⟨s.1, nsmul ab p s.2⟩ : Sigma (mulPDirSys ab p).obj))
    (lift_ok _ _ (fun s d => by
      obtain ⟨i, x⟩ := s
      show Quot.mk _ (⟨i + d, nsmul ab p (iterStep (mulPDirSys ab p) i d x)⟩ :
          Sigma (mulPDirSys ab p).obj) = Quot.mk _ ⟨i, nsmul ab p x⟩
      exact (congrArg (fun y : M => Quot.mk (ColimRel (mulPDirSys ab p))
        (⟨i + d, y⟩ : Sigma (mulPDirSys ab p).obj)) (iterStep_comm ab p i d x).symm).trans
        (mk_adv _ (⟨i, (nsmul ab p x : M)⟩ : Sigma (mulPDirSys ab p).obj) d)))

end MulP

theorem main_proof : type_of% @OMA.S_mo_321546.main := by
  refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro G M gG mM S
    refine ⟨⟨⟨0, fun h _ => mM.act_zero h⟩, ?_, ?_, ?_⟩, ?_, ?_⟩
    · rintro x y ⟨i, hx⟩ ⟨j, hy⟩
      refine ⟨max i j, fun h hh => ?_⟩
      rw [mM.act_add, hx h (mem_le S (le_max_left i j) hh), hy h (mem_le S (le_max_right i j) hh)]
    · rintro x ⟨i, hx⟩
      exact ⟨i, fun h hh => by rw [mM.act_neg, hx h hh]⟩
    · rintro g x ⟨i, hx⟩
      refine ⟨i, fun h hh => ?_⟩
      have hc : S.mem i (gG.mul (gG.mul (gG.inv g) h) g) := by
        have := S.normal i (gG.inv g) hh
        rwa [inv_inv'] at this
      have e : gG.mul h g = gG.mul g (gG.mul (gG.mul (gG.inv g) h) g) := by
        rw [← gG.mul_assoc g, ← gG.mul_assoc g, gG.mul_inv, gG.one_mul]
      rw [← mM.act_mul, e, mM.act_mul, hx _ hc]
    · rintro N mN φ hN n
      obtain ⟨i, hn⟩ := hN n
      exact ⟨i, fun h hh => by rw [← φ.map_act, hn h hh]⟩
    · intro A B C mA mB mC f g hf hex
      have key : ∀ a, IsSmooth mA S a ↔ IsSmooth mB S (f.toFun a) := by
        intro a; constructor
        · rintro ⟨i, ha⟩; exact ⟨i, fun h hh => by rw [← f.map_act, ha h hh]⟩
        · rintro ⟨i, ha⟩; exact ⟨i, fun h hh => hf _ _ (by rw [f.map_act, ha h hh])⟩
      refine ⟨key, fun b hb => ?_⟩
      rw [hex b]
      constructor
      · rintro ⟨a, rfl⟩; exact ⟨a, (key a).2 hb, rfl⟩
      · rintro ⟨a, _, rfl⟩; exact ⟨a, rfl⟩
  · intro G M gG mM S T hST m
    constructor
    · rintro ⟨i, hi⟩
      obtain ⟨j, hj⟩ := hST.1 i
      exact ⟨j, fun h hh => hi h (hj h hh)⟩
    · rintro ⟨j, hj'⟩
      obtain ⟨i, hi⟩ := hST.2 j
      exact ⟨i, fun h hh => hj' h (hi h hh)⟩
  · intro D φ
    refine ⟨Quot.lift (fun s => Quot.mk (ColimRel D) (emb D φ s)) ?_,
      Quot.lift (fun a => Quot.mk (ColimRel (subDirSys D φ)) (pull D φ a)) ?_,
      fun j x => rfl, ?_, ?_⟩
    · exact lift_ok _ _ (fun s d => by
        show Quot.mk _ (emb D φ (adv _ s d)) = _
        rw [emb_adv]; exact mk_adv _ _ _)
    · exact lift_ok D _ (fun a d => emb_quot D φ (by
        rw [mk_emb_pull, mk_emb_pull]; exact mk_adv D a d))
    · intro y
      obtain ⟨a, rfl⟩ := Quot.exists_rep (r := ColimRel D) y
      exact mk_emb_pull D φ a
    · intro x
      obtain ⟨s, rfl⟩ := Quot.exists_rep (r := ColimRel (subDirSys D φ)) x
      exact emb_quot D φ (mk_emb_pull D φ (emb D φ s))
  · intro M ab p f
    show f.toFun ((p : Int) * 1) = nsmul ab p (f.toFun 1)
    rw [Int.mul_one]
    have h0 : f.toFun 0 = ab.zero := by
      have h := f.map_add 0 0
      rw [Int.add_zero] at h
      have e1 := ab.add_assoc (f.toFun 0) (f.toFun 0) (ab.neg (f.toFun 0))
      rw [← h, ab.add_neg, ab.add_comm, ab.zero_add] at e1
      exact e1.symm
    induction p with
    | zero => rw [Nat.cast_zero]; exact h0
    | succ n ih =>
      rw [Nat.cast_succ, f.map_add, ih]
      rfl
  · intro M ab p hp x y
    exact allEq ab p hp x y
  · intro M ab p hinj
    refine ⟨inj0 ab p hinj, mP ab p, fun i m => rfl, ?_, ?_, ?_⟩
    · intro z1 z2
      obtain ⟨⟨i, x⟩, rfl⟩ := Quot.exists_rep (r := ColimRel (mulPDirSys ab p)) z1
      obtain ⟨⟨j, y⟩, rfl⟩ := Quot.exists_rep (r := ColimRel (mulPDirSys ab p)) z2
      intro h
      obtain ⟨d, e, h⟩ := mk_eq (mulPDirSys ab p) (a := ⟨i, nsmul ab p x⟩)
        (b := ⟨j, nsmul ab p y⟩) h
      have h' := (advC ab p i d (nsmul ab p x)).symm.trans (h.trans (advC ab p j e (nsmul ab p y)))
      obtain ⟨h1, h2⟩ := (sigC ab p).mp h'
      have h3 := (iterFn_comm (nsmul ab p) d (x : M)).symm.trans
        (h2.trans (iterFn_comm (nsmul ab p) e (y : M)))
      refine (mkC ab p i (d + 1) x).trans (Eq.trans ?_ (mkC ab p j (e + 1) y).symm)
      congr 1
      apply (sigC ab p).mpr
      exact ⟨by omega, h3⟩
    · intro z
      obtain ⟨⟨i, x⟩, rfl⟩ := Quot.exists_rep (r := ColimRel (mulPDirSys ab p)) z
      exact ⟨(Quot.mk (ColimRel (mulPDirSys ab p)) ⟨i + 1, x⟩ : Colim (mulPDirSys ab p)),
        mk_adv (mulPDirSys ab p) ⟨i, x⟩ 1⟩
    · intro z
      obtain ⟨⟨i, x⟩, rfl⟩ := Quot.exists_rep (r := ColimRel (mulPDirSys ab p)) z
      refine ⟨i, x, ?_⟩
      have hit : ∀ k (y : M), iterFn (mP ab p) k
          (Quot.mk (ColimRel (mulPDirSys ab p)) ⟨i, y⟩) =
          Quot.mk (ColimRel (mulPDirSys ab p)) ⟨i, iterFn (nsmul ab p) k y⟩ := by
        intro k; induction k with
        | zero => intro y; rfl
        | succ k ih => intro y; show mP ab p (iterFn (mP ab p) k _) = _; rw [ih]; rfl
      refine (hit i x).trans ?_
      show _ = Quot.mk _ (⟨0, x⟩ : Sigma (mulPDirSys ab p).obj)
      refine Eq.trans ?_ (mkC ab p 0 i x).symm
      congr 1
      apply (sigC ab p).mpr
      exact ⟨by omega, rfl⟩
  · intro p hp
    have nsInt : ∀ (n : Nat) (a : Int), nsmul intAb n a = n * a := by
      intro n a; induction n with
      | zero => show (0 : Int) = _; simp
      | succ n ih =>
        show nsmul intAb n a + a = _
        rw [ih]; push_cast; ring
    have hinj : ∀ a b : Int, nsmul intAb p a = nsmul intAb p b → a = b := by
      intro a b h; rw [nsInt, nsInt] at h
      exact Int.eq_of_mul_eq_mul_left (by omega) h
    have key : ∀ (hq : 0 < p) (m : Fin p) (n : Nat),
        (nsmul (finModAb p hq) n m).val = (n * m.val) % p := by
      intro hq m n; induction n with
      | zero => show 0 = _; simp
      | succ n ih =>
        show ((nsmul (finModAb p hq) n m).val + m.val) % p = _
        rw [ih, Nat.mod_add_mod, Nat.add_mul, Nat.one_mul]
    have tors : ∀ (hq : 0 < p) (m : Fin p), nsmul (finModAb p hq) p m = (finModAb p hq).zero := by
      intro hq m; apply Fin.ext; rw [key]; show p * m.val % p = 0; simp
    refine ⟨inj0 intAb p hinj, fun h => absurd (inj0 intAb p hinj 1 0 h) (by omega), ?_⟩
    exact allEq _ _ (tors _)

end OMA.P321546

theorem OMA.solution : type_of% @OMA.S_mo_321546.main := OMA.P321546.main_proof
