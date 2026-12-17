-- Upstream: statements/mo-459341.lean (declaration OMA.S_mo_459341.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_459341
import Mathlib

open OMA.S_mo_459341

namespace OMA.P_mo_459341

theorem add_zero' (K : FieldData) (a : K.Carrier) : K.add a K.zero = a := by
  rw [K.add_comm, K.zero_add]

theorem neg_add' (K : FieldData) (a : K.Carrier) : K.add (K.neg a) a = K.zero := by
  rw [K.add_comm, K.add_neg]

theorem mul_one' (K : FieldData) (a : K.Carrier) : K.mul a K.one = a := by
  rw [K.mul_comm, K.one_mul]

theorem right_distrib' (K : FieldData) (a b c : K.Carrier) :
    K.mul (K.add a b) c = K.add (K.mul a c) (K.mul b c) := by
  rw [K.mul_comm, K.left_distrib, K.mul_comm c a, K.mul_comm c b]

theorem mul_zero' (K : FieldData) (a : K.Carrier) : K.mul a K.zero = K.zero := by
  have h1 : K.add (K.mul a K.zero) (K.mul a K.zero) = K.add (K.mul a K.zero) K.zero := by
    rw [← K.left_distrib, K.zero_add, add_zero']
  have h2 := congrArg (fun t => K.add (K.neg (K.mul a K.zero)) t) h1
  rw [← K.add_assoc, ← K.add_assoc, neg_add', K.zero_add, K.zero_add] at h2
  exact h2

theorem zero_mul' (K : FieldData) (a : K.Carrier) : K.mul K.zero a = K.zero := by
  rw [K.mul_comm, mul_zero']

instance instCR (K : FieldData) : CommRing K.Carrier where
  add := K.add
  add_assoc := K.add_assoc
  zero := K.zero
  zero_add := K.zero_add
  add_zero := add_zero' K
  nsmul := @nsmulRec K.Carrier ⟨K.zero⟩ ⟨K.add⟩
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  neg := K.neg
  sub := fun a b => K.add a (K.neg b)
  sub_eq_add_neg := fun _ _ => rfl
  zsmul := @zsmulRec K.Carrier ⟨K.zero⟩ ⟨K.add⟩ ⟨K.neg⟩ (@nsmulRec K.Carrier ⟨K.zero⟩ ⟨K.add⟩)
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl
  neg_add_cancel := neg_add' K
  add_comm := K.add_comm
  mul := K.mul
  left_distrib := K.left_distrib
  right_distrib := right_distrib' K
  zero_mul := zero_mul' K
  mul_zero := mul_zero' K
  mul_assoc := K.mul_assoc
  one := K.one
  one_mul := K.one_mul
  mul_one := mul_one' K
  mul_comm := K.mul_comm

theorem cadd (K : FieldData) (a b : K.Carrier) : K.add a b = a + b := rfl
theorem cmul (K : FieldData) (a b : K.Carrier) : K.mul a b = a * b := rfl
theorem cneg (K : FieldData) (a : K.Carrier) : K.neg a = -a := rfl
theorem czero (K : FieldData) : K.zero = 0 := rfl
theorem cone (K : FieldData) : K.one = 1 := rfl
theorem csub (K : FieldData) (a b : K.Carrier) : K.sub a b = a - b := by
  show a + -b = a - b
  ring

theorem zne (K : FieldData) : (1 : K.Carrier) ≠ 0 := fun h => K.zero_ne_one h.symm

theorem minv (K : FieldData) (a : K.Carrier) (ha : a ≠ 0) : a * K.inv a = 1 :=
  K.mul_inv_cancel a ha

theorem dom (K : FieldData) (a b : K.Carrier) (h : a * b = 0) : a = 0 ∨ b = 0 := by
  by_cases ha : a = 0
  · exact Or.inl ha
  · right
    have h1 := minv K a ha
    calc b = (a * K.inv a) * b := by rw [h1, one_mul]
      _ = K.inv a * (a * b) := by ring
      _ = 0 := by rw [h, mul_zero]

theorem cancel (K : FieldData) (a b : K.Carrier) (h : a * b = 0) (ha : a ≠ 0) : b = 0 :=
  (dom K a b h).resolve_left ha

theorem m0_eq (K : FieldData) (lam : K.Carrier) :
    (hypergeomLS K lam).M0.mat = ⟨K.one, K.one, K.zero, K.one⟩ := rfl
theorem m1_eq (K : FieldData) (lam : K.Carrier) :
    (hypergeomLS K lam).M1.mat = ⟨K.one, K.zero, lam, K.one⟩ := rfl
theorem minf_eq (K : FieldData) (lam : K.Carrier) :
    (hypergeomLS K lam).Minf.mat = ⟨K.one, K.neg K.one, K.neg lam, K.add K.one lam⟩ := rfl

theorem mat_assoc (K : FieldData) (A B C : Mat2 K) :
    Mat2.mul (Mat2.mul A B) C = Mat2.mul A (Mat2.mul B C) := by
  obtain ⟨a1, b1, c1, d1⟩ := A
  obtain ⟨a2, b2, c2, d2⟩ := B
  obtain ⟨a3, b3, c3, d3⟩ := C
  simp only [Mat2.mul, Mat2.mk.injEq, cadd, cmul]
  refine ⟨by ring, by ring, by ring, by ring⟩

theorem mat_mul_id (K : FieldData) (A : Mat2 K) : Mat2.mul A (Mat2.id K) = A := by
  obtain ⟨a1, b1, c1, d1⟩ := A
  simp only [Mat2.mul, Mat2.id, Mat2.mk.injEq, cadd, cmul, czero, cone]
  refine ⟨by ring, by ring, by ring, by ring⟩

theorem mat_id_mul (K : FieldData) (A : Mat2 K) : Mat2.mul (Mat2.id K) A = A := by
  obtain ⟨a1, b1, c1, d1⟩ := A
  simp only [Mat2.mul, Mat2.id, Mat2.mk.injEq, cadd, cmul, czero, cone]
  refine ⟨by ring, by ring, by ring, by ring⟩

def idGL (K : FieldData) : GL2 K :=
  ⟨Mat2.id K, Mat2.id K, mat_mul_id K _, mat_mul_id K _⟩

theorem conj_comm (K : FieldData) (P : GL2 K) (A B : Mat2 K)
    (h : Mat2.mul (Mat2.mul P.mat A) P.inv = B) : Mat2.mul P.mat A = Mat2.mul B P.mat := by
  rw [← h, mat_assoc, P.inv_mul, mat_mul_id]

theorem iso_eq (K : FieldData) (lam mu : K.Carrier)
    (h : GlobalIso (hypergeomLS K lam) (hypergeomLS K mu)) : lam = mu := by
  obtain ⟨P, h0, h1⟩ := h
  have e0 := conj_comm K P _ _ h0
  have e1 := conj_comm K P _ _ h1
  have hPI := P.mul_inv
  rw [m0_eq, m0_eq] at e0
  rw [m1_eq, m1_eq] at e1
  generalize P.inv = Q at hPI
  generalize P.mat = M at e0 e1 hPI
  obtain ⟨a, b, c, d⟩ := M
  obtain ⟨qa, qb, qc, qd⟩ := Q
  simp only [Mat2.mul, Mat2.id, Mat2.mk.injEq, cadd, cmul, czero, cone] at e0 e1 hPI
  obtain ⟨e0a, e0b, -, -⟩ := e0
  obtain ⟨-, -, e1c, -⟩ := e1
  obtain ⟨-, -, -, hd⟩ := hPI
  have hc : c = 0 := by linear_combination -e0a
  have had : a = d := by linear_combination e0b
  have hdne : d ≠ 0 := by
    intro hd0
    rw [hc, hd0] at hd
    apply zne K
    rw [← hd]
    ring
  have : d * (lam - mu) = 0 := by
    rw [hc, had] at e1c
    linear_combination e1c
  have := cancel K _ _ this hdne
  linear_combination this

theorem irred (K : FieldData) (lam : K.Carrier) (hl : lam ≠ K.zero) :
    IsIrreduciblePair K (hypergeomLS K lam).M0.mat (hypergeomLS K lam).M1.mat := by
  rintro ⟨x, y, α, β, hxy, e1, e2, e3, e4⟩
  rw [m0_eq] at e1 e2
  rw [m1_eq] at e3 e4
  simp only [cadd, cmul, czero, cone] at e1 e2 e3 e4 hxy hl
  have hy : y = 0 := by
    by_contra hy
    have h1 : y * (α - 1) = 0 := by linear_combination -e2
    have h2 := cancel K _ _ h1 hy
    apply hy
    linear_combination e1 + x * h2
  rw [hy] at hxy e3 e4
  have hx : x ≠ 0 := by
    rcases hxy with h | h
    · exact h
    · exact absurd rfl h
  have h1 : x * (β - 1) = 0 := by linear_combination -e3
  have hb := cancel K _ _ h1 hx
  have h2 : x * lam = 0 := by linear_combination e4
  exact hl (cancel K _ _ h2 hx)

theorem p1 (K : FieldData) (lam : K.Carrier) (hl : lam ≠ K.zero) :
    IsSL2 (hypergeomLS K lam).M0.mat ∧
    IsSL2 (hypergeomLS K lam).M1.mat ∧
    IsSL2 (hypergeomLS K lam).Minf.mat ∧
    IsUnipotent2 K (hypergeomLS K lam).M0.mat ∧
    IsUnipotent2 K (hypergeomLS K lam).M1.mat ∧
    IsIrreduciblePair K (hypergeomLS K lam).M0.mat (hypergeomLS K lam).M1.mat := by
  refine ⟨?_, ?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, irred K lam hl⟩
  · rw [m0_eq]; simp only [IsSL2, Mat2.det, csub, cmul, czero, cone]; ring
  · rw [m1_eq]; simp only [IsSL2, Mat2.det, csub, cmul, czero, cone]; ring
  · rw [minf_eq]; simp only [IsSL2, Mat2.det, csub, cmul, cadd, cneg, cone]; ring
  · rw [m0_eq]; intro h
    have := congrArg Mat2.b h
    simp only [Mat2.id] at this
    exact K.zero_ne_one this.symm
  · rw [m0_eq]
    simp only [Mat2.mul, Mat2.sub, Mat2.add, Mat2.neg, Mat2.id, Mat2.zero, Mat2.mk.injEq,
      cadd, cmul, cneg, czero, cone]
    refine ⟨by ring, by ring, by ring, by ring⟩
  · rw [m1_eq]; intro h
    have := congrArg Mat2.c h
    simp only [Mat2.id] at this
    exact hl this
  · rw [m1_eq]
    simp only [Mat2.mul, Mat2.sub, Mat2.add, Mat2.neg, Mat2.id, Mat2.zero, Mat2.mk.injEq,
      cadd, cmul, cneg, czero, cone]
    refine ⟨by ring, by ring, by ring, by ring⟩

def diagGL (K : FieldData) (k k' : K.Carrier) (hk : k * k' = 1) : GL2 K where
  mat := ⟨K.one, K.zero, K.zero, k⟩
  inv := ⟨K.one, K.zero, K.zero, k'⟩
  mul_inv := by
    simp only [Mat2.mul, Mat2.id, Mat2.mk.injEq, cadd, cmul, czero, cone]
    refine ⟨by ring, by ring, by ring, by linear_combination hk⟩
  inv_mul := by
    simp only [Mat2.mul, Mat2.id, Mat2.mk.injEq, cadd, cmul, czero, cone]
    refine ⟨by ring, by ring, by ring, by linear_combination hk⟩

theorem p2 (K : FieldData) (lam mu : K.Carrier) (hl : lam ≠ K.zero) (hm : mu ≠ K.zero) :
    SameLocalMonodromyAt01 (hypergeomLS K lam) (hypergeomLS K mu) := by
  refine ⟨⟨idGL K, ?_⟩, ?_⟩
  · simp only [idGL, mat_id_mul, mat_mul_id, m0_eq]
  · have hl' : lam * K.inv lam = 1 := minv K lam hl
    have hm' : mu * K.inv mu = 1 := minv K mu hm
    refine ⟨diagGL K (mu * K.inv lam) (lam * K.inv mu) (by linear_combination (mu * K.inv mu) * hl' + hm'), ?_⟩
    rw [m1_eq, m1_eq]
    simp only [diagGL, Mat2.mul, Mat2.mk.injEq, cadd, cmul, czero, cone]
    refine ⟨by ring, by ring, by linear_combination mu * hl',
      by linear_combination (mu * K.inv mu) * hl' + hm'⟩

theorem p3 (K : FieldData) (lam mu : K.Carrier) :
    GlobalIso (hypergeomLS K lam) (hypergeomLS K mu) ↔ lam = mu := by
  refine ⟨iso_eq K lam mu, ?_⟩
  rintro rfl
  exact ⟨idGL K, by simp only [idGL, mat_id_mul, mat_mul_id],
    by simp only [idGL, mat_id_mul, mat_mul_id]⟩

theorem katz_eq (K : FieldData) (a b : K.Carrier) (ha : a ≠ K.zero) (hb : b ≠ K.zero) :
    katzParam K a = katzParam K b ↔ a = b ∨ a = K.inv b := by
  have ha' : a * K.inv a = 1 := minv K a ha
  have hb' : b * K.inv b = 1 := minv K b hb
  simp only [katzParam, csub, cadd, cone]
  constructor
  · intro h
    have h1 : (a - b) * (a * b - 1) = 0 := by
      linear_combination (a * b) * h - b * ha' + a * hb'
    rcases dom K _ _ h1 with h2 | h2
    · left; linear_combination h2
    · right
      linear_combination K.inv b * h2 - a * hb'
  · rintro (rfl | rfl)
    · rfl
    · have : K.inv (K.inv b) = b := by
        have h1 : K.inv b * K.inv (K.inv b) = 1 := minv K _ ha
        linear_combination b * h1 - K.inv (K.inv b) * hb'
      rw [this]
      ring

end OMA.P_mo_459341

open OMA.P_mo_459341 in
theorem OMA.solution : type_of% @OMA.S_mo_459341.main := by
  refine ⟨fun K lam hl => p1 K lam hl, fun K lam mu hl hm => p2 K lam mu hl hm,
    fun K lam mu => p3 K lam mu, ?_, ?_, ?_, ?_, ?_⟩
  · intro K χ t hχ
    have h1 : χ * K.inv χ = 1 := minv K χ hχ
    rw [minf_eq]
    simp only [CharPolyEval, Mat2.tr, Mat2.det, katzParam, csub, cadd, cmul, cneg, cone]
    linear_combination -h1
  · intro K a b ha hb
    rw [p3]
    exact katz_eq K a b ha hb
  · intro K X Y
    obtain ⟨a, b, c, d⟩ := X
    obtain ⟨e, f, g, h⟩ := Y
    simp only [DualMat2.mul, congK1Embed, DualMat2.id, Mat2.mul, Mat2.add, Mat2.neg, Mat2.id,
      Mat2.zero, DualMat2.mk.injEq, Mat2.mk.injEq, cadd, cmul, cneg, czero, cone]
    refine ⟨⟨⟨by ring, by ring, by ring, by ring⟩, ⟨by ring, by ring, by ring, by ring⟩⟩,
      ⟨⟨by ring, by ring, by ring, by ring⟩, ⟨by ring, by ring, by ring, by ring⟩⟩⟩
  · rintro K ⟨lam, mu, hl, hm, hlm⟩ G D fourier res hf hr
    refine ⟨fourier (hypergeomLS K lam), fourier (hypergeomLS K mu), ?_,
      hr _ _ (p2 K lam mu hl hm)⟩
    intro h
    exact hlm (iso_eq K lam mu (hf _ _ h))
  · have h2 : katzParam F7 ⟨2, by decide⟩ ≠ F7.zero :=
      @of_decide_eq_false _ (instDecidableEqFin 7 _ _) rfl
    have h3 : katzParam F7 ⟨3, by decide⟩ ≠ F7.zero :=
      @of_decide_eq_false _ (instDecidableEqFin 7 _ _) rfl
    have h23 : katzParam F7 ⟨2, by decide⟩ ≠ katzParam F7 ⟨3, by decide⟩ :=
      @of_decide_eq_false _ (instDecidableEqFin 7 _ _) rfl
    refine ⟨irred F7 _ h2, irred F7 _ h3, p2 F7 _ _ h2 h3, ?_⟩
    rw [p3]
    exact h23
