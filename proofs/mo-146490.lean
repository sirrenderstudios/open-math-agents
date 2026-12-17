-- Upstream: statements/mo-146490.lean (declaration OMA.S_mo_146490.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_146490
import Mathlib

open OMA.S_mo_146490

namespace OMA.S_mo_146490.Aux

def toACG {A : Type} (G : AbGrp A) : AddCommGroup A :=
  letI : Zero A := ⟨G.zero⟩
  letI : Add A := ⟨G.add⟩
  letI : Neg A := ⟨G.neg⟩
  { add := G.add
    zero := G.zero
    neg := G.neg
    add_assoc := G.add_assoc
    zero_add := G.zero_add
    add_zero := fun x => by
      show G.add x G.zero = x
      rw [G.add_comm, G.zero_add]
    add_comm := G.add_comm
    neg_add_cancel := G.add_left_neg
    nsmul := nsmulRec
    zsmul := zsmulRec }

theorem nsmul_eq {A : Type} (G : AbGrp A) (n : ℕ) (x : A) :
    letI := toACG G
    nsmul G n x = n • x := by
  letI := toACG G
  induction n with
  | zero => rw [zero_nsmul]; rfl
  | succ n ih => rw [succ_nsmul, ← ih]; rfl

theorem tors_iff {A : Type} (G : AbGrp A) (x : A) :
    letI := toACG G
    IsTorsion G x ↔ ∃ n : ℕ, 0 < n ∧ n • x = 0 := by
  letI := toACG G
  simp only [IsTorsion, nsmul_eq]
  rfl

def homOf {A B : Type} (GA : AbGrp A) (GB : AbGrp B) (f : A → B) (hf : IsAbHom GA GB f) :
    letI := toACG GA
    letI := toACG GB
    A →+ B :=
  letI := toACG GA
  letI := toACG GB
  AddMonoidHom.mk' f hf

theorem tors_inv {A : Type} (G : AbGrp A) (p q : A × { d : ℕ // 0 < d })
    (h : TensorQRel G p q) : IsTorsion G p.1 → IsTorsion G q.1 := by
  letI := toACG G
  obtain ⟨k, hk, hkq⟩ := h
  rw [nsmul_eq, nsmul_eq] at hkq
  rw [tors_iff, tors_iff]
  rintro ⟨n, hn, hna⟩
  refine ⟨n * (k * p.2.val), Nat.mul_pos hn (Nat.mul_pos hk p.2.2), ?_⟩
  rw [mul_nsmul', ← hkq, ← mul_nsmul', mul_comm, mul_nsmul', hna, nsmul_zero]

theorem part1 {A : Type} (GA : AbGrp A) :
    (∀ a : A, toTensorQ GA a = tensorQZero GA ↔ IsTorsion GA a) ∧
      ((∀ q : TensorQ GA, q = tensorQZero GA) ↔ (∀ a : A, IsTorsion GA a)) := by
  letI := toACG GA
  let T : TensorQ GA → Prop := Quot.lift (fun p => IsTorsion GA p.1)
    (fun p q h => propext ⟨tors_inv GA p q h, fun hq => by
      obtain ⟨k, hk, hkq⟩ := h
      exact tors_inv GA q p ⟨k, hk, hkq.symm⟩ hq⟩)
  have T0 : T (tensorQZero GA) := by
    show IsTorsion GA GA.zero
    exact (tors_iff GA _).mpr ⟨1, one_pos, by rw [one_nsmul]; rfl⟩
  have key : ∀ a : A, toTensorQ GA a = tensorQZero GA ↔ IsTorsion GA a := by
    intro a
    constructor
    · intro h
      have : T (toTensorQ GA a) := by rw [h]; exact T0
      exact this
    · intro h
      obtain ⟨n, hn, hna⟩ := (tors_iff GA a).mp h
      apply Quot.sound
      refine ⟨n, hn, ?_⟩
      rw [nsmul_eq, nsmul_eq]
      show (n * 1) • a = (n * 1) • (0 : A)
      rw [mul_one, hna, nsmul_zero]
  refine ⟨key, ⟨fun h a => (key a).mp (h _), fun h q => ?_⟩⟩
  induction q using Quot.ind with
  | mk p =>
    obtain ⟨a, d⟩ := p
    obtain ⟨n, hn, hna⟩ := (tors_iff GA a).mp (h a)
    apply Quot.sound
    refine ⟨n, hn, ?_⟩
    rw [nsmul_eq, nsmul_eq]
    show (n * 1) • a = (n * d.val) • (0 : A)
    rw [mul_one, hna, nsmul_zero]

theorem divzero {V : Type} (Q : QVecSpace V) (v : V) (n : ℕ) (hn : 0 < n)
    (h : nsmul Q.toAbGrp n v = Q.zero) : v = Q.zero := by
  have e1 := Q.divNat_nsmul n hn v
  have e2 := Q.divNat_nsmul n hn Q.zero
  have hz : nsmul Q.toAbGrp n Q.zero = Q.zero := by
    letI := toACG Q.toAbGrp
    rw [nsmul_eq]; exact nsmul_zero n
  rw [hz] at e2
  rw [h] at e1
  rw [← e1, e2]

/-- c1 is injective and its image is the kernel of j. -/
theorem c1_inj (D : ExpHodgeData) (hv : H1CVanishes D) (L1 L2 : D.Pic)
    (h : D.c1 L1 = D.c1 L2) : L1 = L2 := by
  letI := toACG D.gPic
  letI := toACG D.gH2Z
  letI := toACG D.gH1O.toAbGrp
  let c := homOf D.gPic D.gH2Z D.c1 D.c1_hom
  let e := homOf D.gH1O.toAbGrp D.gPic D.expMap D.exp_hom
  have hc : c (L1 - L2) = 0 := by
    rw [map_sub]; show D.c1 L1 - D.c1 L2 = 0; rw [h, sub_self]
  obtain ⟨a, ha⟩ := (D.exact_Pic (L1 - L2)).mp hc
  have ha0 : a = 0 := hv.2 a
  have : e a = 0 := by rw [ha0, map_zero]
  have h2 : L1 - L2 = 0 := by rw [← ha]; exact this
  exact sub_eq_zero.mp h2

theorem tors_in_image (D : ExpHodgeData) (y : D.H2Z) (hy : IsTorsion D.gH2Z y) :
    ∃ L, D.c1 L = y := by
  apply (D.exact_H2Z y).mp
  letI := toACG D.gH2Z
  letI := toACG D.gH2O.toAbGrp
  let j := homOf D.gH2Z D.gH2O.toAbGrp D.jMap D.j_hom
  obtain ⟨n, hn, hny⟩ := (tors_iff D.gH2Z y).mp hy
  apply divzero D.gH2O _ n hn
  rw [nsmul_eq]
  show n • j y = 0
  rw [← map_nsmul, hny, map_zero]

theorem c1_zero (D : ExpHodgeData) : D.c1 D.gPic.zero = D.gH2Z.zero := by
  letI := toACG D.gPic
  letI := toACG D.gH2Z
  exact map_zero (homOf D.gPic D.gH2Z D.c1 D.c1_hom)

theorem c1_nsmul (D : ExpHodgeData) (n : ℕ) (L : D.Pic) :
    D.c1 (nsmul D.gPic n L) = nsmul D.gH2Z n (D.c1 L) := by
  induction n with
  | zero => exact c1_zero D
  | succ n ih => rw [nsmul, nsmul, D.c1_hom, ih]

theorem ch1_iff (D : ExpHodgeData) (L : D.Pic) : IsCH1Zero D L ↔ IsTorsion D.gH2Z (D.c1 L) :=
  (part1 D.gH2Z).1 _

end OMA.S_mo_146490.Aux

open OMA.S_mo_146490.Aux in
theorem OMA.solution : type_of% @OMA.S_mo_146490.main := by
  have GRP : ∀ D : ExpHodgeData, ∃ G : AbGrp (CH1Zero D), IsCH1ZeroGrp D G := by
    intro D
    letI := toACG D.gPic
    letI := toACG D.gH2Z
    let c := homOf D.gPic D.gH2Z D.c1 D.c1_hom
    have hcl : ∀ L, IsCH1Zero D L ↔ ∃ n : ℕ, 0 < n ∧ n • c L = 0 := fun L =>
      (ch1_iff D L).trans (tors_iff _ _)
    have mem0 : IsCH1Zero D 0 := (hcl 0).mpr ⟨1, one_pos, by rw [map_zero, nsmul_zero]⟩
    have memadd : ∀ x y, IsCH1Zero D x → IsCH1Zero D y → IsCH1Zero D (x + y) := by
      intro x y hx hy
      obtain ⟨n, hn, hnx⟩ := (hcl x).mp hx
      obtain ⟨m, hm, hmy⟩ := (hcl y).mp hy
      refine (hcl _).mpr ⟨n * m, Nat.mul_pos hn hm, ?_⟩
      have e1 : (n * m) • c x = 0 := by rw [mul_comm, ← smul_smul, hnx, smul_zero]
      have e2 : (n * m) • c y = 0 := by rw [← smul_smul, hmy, smul_zero]
      rw [map_add, smul_add, e1, e2, add_zero]
    have memneg : ∀ x, IsCH1Zero D x → IsCH1Zero D (-x) := by
      intro x hx
      obtain ⟨n, hn, hnx⟩ := (hcl x).mp hx
      exact (hcl _).mpr ⟨n, hn, by rw [map_neg, smul_neg, hnx, neg_zero]⟩
    refine ⟨{ zero := ⟨0, mem0⟩
              add := fun x y => ⟨x.val + y.val, memadd _ _ x.2 y.2⟩
              neg := fun x => ⟨-x.val, memneg _ x.2⟩
              add_assoc := fun x y z => Subtype.ext (add_assoc _ _ _)
              add_comm := fun x y => Subtype.ext (add_comm _ _)
              zero_add := fun x => Subtype.ext (zero_add _)
              add_left_neg := fun x => Subtype.ext (neg_add_cancel _) }, rfl, fun _ _ => rfl,
              fun _ => rfl⟩
  have NS : ∀ (D : ExpHodgeData) (G : AbGrp (CH1Zero D)), IsCH1ZeroGrp D G →
      ∀ (n : ℕ) (x : CH1Zero D), (nsmul G n x).val = nsmul D.gPic n x.val := by
    intro D G hG n x
    induction n with
    | zero => exact hG.1
    | succ n ih => rw [nsmul, nsmul, hG.2.1, ih]
  refine ⟨fun GA => part1 GA, ?_, ?_, ?_, ?_⟩
  · intro D hv
    refine ⟨fun z => ?_, fun L1 L2 h => c1_inj D hv L1 L2 h, fun L hL => ?_⟩
    · induction z using Quot.ind with
      | mk x =>
        rw [hv.2 x]; rfl
    · apply c1_inj D hv
      rw [hL]
      letI := toACG D.gPic
      letI := toACG D.gH2Z
      exact (map_zero (homOf D.gPic D.gH2Z D.c1 D.c1_hom)).symm
  · intro D hv
    obtain ⟨G, hG⟩ := GRP D
    have tor : ∀ x : CH1Zero D, IsTorsion G x := by
      intro x
      obtain ⟨n, hn, hnx⟩ := (ch1_iff D x.val).mp x.2
      refine ⟨n, hn, Subtype.ext ?_⟩
      rw [NS D G hG, hG.1]
      apply c1_inj D hv
      rw [c1_nsmul, hnx, c1_zero]
    refine ⟨G, fun x => ⟨D.c1 x.val, (ch1_iff D x.val).mp x.2⟩, hG, fun x => rfl,
      fun x y h => Subtype.ext (c1_inj D hv _ _ (congrArg Subtype.val h)), fun y => ?_, tor,
      (part1 G).2.mpr tor⟩
    obtain ⟨L, hL⟩ := tors_in_image D y.val y.2
    exact ⟨⟨L, (ch1_iff D L).mpr (hL ▸ y.2)⟩, Subtype.ext hL⟩
  · intro D hv
    letI := toACG D.gPic
    letI := toACG D.gH2Z
    have c0 : D.c1 D.gPic.zero = D.gH2Z.zero :=
      map_zero (homOf D.gPic D.gH2Z D.c1 D.c1_hom)
    constructor
    · intro h y hy
      obtain ⟨L, hL⟩ := tors_in_image D y hy
      have := h L ((ch1_iff D L).mpr (hL ▸ hy))
      rw [← hL, this, c0]
    · intro h L hL
      apply c1_inj D hv
      rw [c0]
      exact h _ ((ch1_iff D L).mp hL)
  · intro m hm
    have hm0 : NeZero m := ⟨by omega⟩
    let GZ : AbGrp (ZMod m) := ⟨0, (· + ·), (- ·), add_assoc, add_comm, zero_add, neg_add_cancel⟩
    let GU : AbGrp Unit := ⟨(), fun _ _ => (), fun _ => (), fun _ _ _ => rfl, fun _ _ => rfl,
      fun _ => rfl, fun _ => rfl⟩
    let QU : QVecSpace Unit := ⟨GU, fun _ _ _ => (), fun _ _ _ => rfl, fun _ _ _ => rfl⟩
    let D : ExpHodgeData :=
      { H10 := Unit, H1O := Unit, H1Z := Unit, Pic := ZMod m, H2Z := ZMod m, H2O := Unit
        gH10 := QU, gH1O := QU, gH1Z := GU, gPic := GZ, gH2Z := GZ, gH2O := QU
        iota := fun _ => (), expMap := fun _ => 0, c1 := id, jMap := fun _ => ()
        iota_hom := fun _ _ => rfl
        exp_hom := fun _ _ => (add_zero (0 : ZMod m)).symm
        c1_hom := fun _ _ => rfl
        j_hom := fun _ _ => rfl
        exact_Pic := fun b => ⟨fun h => ⟨(), h.symm⟩, fun ⟨_, h⟩ => h.symm⟩
        exact_H2Z := fun b => ⟨fun _ => ⟨b, rfl⟩, fun _ => rfl⟩ }
    have hv : H1CVanishes D := ⟨fun _ => rfl, fun _ => rfl⟩
    obtain ⟨G, hG⟩ := GRP D
    have nsZ : ∀ (n : ℕ) (x : ZMod m), nsmul GZ n x = n • x := by
      intro n x
      induction n with
      | zero => rw [zero_nsmul]; rfl
      | succ n ih => rw [succ_nsmul, ← ih]; rfl
    have hL1 : IsCH1Zero D (1 : ZMod m) := by
      rw [ch1_iff]
      refine ⟨m, by omega, ?_⟩
      show nsmul GZ m 1 = 0
      rw [nsZ, nsmul_eq_mul, mul_one, ZMod.natCast_self]
    refine ⟨D, G, (⟨1, hL1⟩ : CH1Zero D), hv, hG, ?_, ?_, ?_, ?_⟩
    · show (1 : ZMod m) ≠ 0
      haveI : Fact (1 < m) := ⟨by omega⟩
      exact one_ne_zero
    · apply Subtype.ext
      refine ((NS D G hG m _).trans ?_).trans hG.1.symm
      show nsmul GZ m 1 = 0
      rw [nsZ, nsmul_eq_mul, mul_one, ZMod.natCast_self]
    · intro k hk hkm h
      have := (NS D G hG k _).symm.trans ((congrArg Subtype.val h).trans hG.1)
      change nsmul GZ k 1 = 0 at this
      rw [nsZ, nsmul_eq_mul, mul_one, ZMod.natCast_eq_zero_iff] at this
      exact absurd (Nat.le_of_dvd hk this) (by omega)
    · apply (part1 G).2.mpr
      intro x
      obtain ⟨n, hn, hnx⟩ := (ch1_iff D x.val).mp x.2
      refine ⟨n, hn, Subtype.ext ?_⟩
      rw [NS D G hG, hG.1]
      exact hnx
