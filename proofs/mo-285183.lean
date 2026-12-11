-- Upstream: statements/mo-285183.lean (declaration OMA.S_mo_285183.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_285183
import Mathlib

open OMA.S_mo_285183

namespace SB285183

def L : AddSubgroup ℂ where
  carrier := {z | GaussianLattice z}
  add_mem' := by
    rintro a b ⟨⟨m1, h1⟩, ⟨n1, h2⟩⟩ ⟨⟨m2, h3⟩, ⟨n2, h4⟩⟩
    exact ⟨⟨m1 + m2, by simp [h1, h3]⟩, ⟨n1 + n2, by simp [h2, h4]⟩⟩
  zero_mem' := ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩
  neg_mem' := by
    rintro a ⟨⟨m, h1⟩, ⟨n, h2⟩⟩
    exact ⟨⟨-m, by simp [h1]⟩, ⟨-n, by simp [h2]⟩⟩

abbrev Q := ℂ ⧸ L

def φ : EllCurve → Q := Quotient.lift (fun z : ℂ => (z : Q)) (fun z w h => by
  rw [QuotientAddGroup.eq, show -z + w = -(z - w) by ring]
  exact L.neg_mem h)

lemma φ_mk (z : ℂ) : φ (ellMk z) = (z : Q) := rfl

lemma φ_inj : Function.Injective φ := by
  intro x y h
  obtain ⟨a, rfl⟩ := Quotient.exists_rep x
  obtain ⟨b, rfl⟩ := Quotient.exists_rep y
  change (a : Q) = (b : Q) at h
  apply Quotient.sound
  have := QuotientAddGroup.eq.1 h
  show a - b ∈ L
  rw [show a - b = -(-a + b) by ring]
  exact L.neg_mem this

lemma φ_add (x y : EllCurve) : φ (ellAdd x y) = φ x + φ y := by
  obtain ⟨a, rfl⟩ := Quotient.exists_rep x
  obtain ⟨b, rfl⟩ := Quotient.exists_rep y
  show ((a + b : ℂ) : Q) = (a : Q) + (b : Q)
  exact QuotientAddGroup.mk_add L a b

lemma φ_zero : φ ellZero = 0 := rfl

lemma φ_nsmul (n : ℕ) (x : EllCurve) : φ (ellNsmul n x) = n • φ x := by
  induction n with
  | zero => show (0 : Q) = _; simp
  | succ n ih => rw [ellNsmul, φ_add, ih, succ_nsmul]

lemma memL (z : ℂ) : (z : Q) = 0 ↔ GaussianLattice z := QuotientAddGroup.eq_zero_iff z

lemma free_inj {G X : Type} [AddGroup G] {act : G → X → X} (hf : FreeAddAction G X act)
    {g h : G} {x : X} (e : act g x = act h x) : g = h := by
  have e2 : act (-h + g) x = x := by
    rw [hf.2.1, e, ← hf.2.1, neg_add_cancel, hf.1]
  have := hf.2.2 _ _ e2
  rw [neg_add_eq_zero] at this
  exact this.symm

lemma graph_inj {G X : Type} [AddGroup G] {act : G → X → X} (hf : FreeAddAction G X act) :
    Function.Injective (actionGraph act) := by
  rintro ⟨g, x⟩ ⟨h, y⟩ e
  simp only [actionGraph, Prod.mk.injEq] at e
  obtain ⟨rfl, e⟩ := e
  rw [free_inj hf e]

lemma orbit_iff {G X : Type} (act : G → X → X) (x y : X) :
    OrbitRel act x y ↔ ∃ p : G × X, actionGraph act p = (x, y) := by
  constructor
  · rintro ⟨g, hg⟩; exact ⟨(g, x), by simp [actionGraph, hg]⟩
  · rintro ⟨⟨g, z⟩, hp⟩
    simp only [actionGraph, Prod.mk.injEq] at hp
    obtain ⟨rfl, h⟩ := hp
    exact ⟨g, h⟩

lemma bij {G X : Type} [AddGroup G] {act : G → X → X} (hf : FreeAddAction G X act) (x : X) :
    Function.Bijective (fun n : G => (⟨act n x, ⟨n, rfl⟩⟩ : { y : X // OrbitRel act x y })) := by
  refine ⟨fun g h e => free_inj hf (congrArg Subtype.val e), ?_⟩
  rintro ⟨y, ⟨g, rfl⟩⟩
  exact ⟨g, rfl⟩

lemma notqc {G X : Type} [Infinite G] [Nonempty X] : DiagonalNotQuasiCompact G X := by
  intro s
  obtain ⟨g, hg⟩ := Infinite.exists_notMem_finset s
  exact ⟨(g, Classical.arbitrary X), hg⟩

instance : Nonempty EllCurve := ⟨ellZero⟩

lemma free_of {G : Type} [AddGroup G] (act : G → EllCurve → EllCurve) (c : G → Q)
    (hact : ∀ g x, φ (act g x) = φ x + c g) (h0 : c 0 = 0)
    (hadd : ∀ g h, c (g + h) = c g + c h) (hz : ∀ g, c g = 0 → g = 0) :
    FreeAddAction G EllCurve act := by
  refine ⟨fun x => φ_inj ?_, fun g h x => φ_inj ?_, fun g x e => hz g ?_⟩
  · rw [hact, h0, add_zero]
  · rw [hact, hact, hact, hadd]; abel
  · have := congrArg φ e
    rw [hact] at this
    simpa using this

lemma int_sqrt {r : ℝ} (hr : Irrational r) {n m : ℤ} (h : (n : ℝ) * r = m) : n = 0 := by
  by_contra hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  exact hr ⟨(m : ℚ) / n, by push_cast; rw [div_eq_iff hn']; linarith⟩

lemma ndet (p q : ℂ × ℂ) (hp : p.1 ≠ 0 ∨ p.2 ≠ 0) (hq : q.1 ≠ 0 ∨ q.2 ≠ 0)
    (h : ¬ P1Eq p q) : p.1 * q.2 - p.2 * q.1 ≠ 0 := by
  intro hD
  apply h
  rcases hp with hp | hp
  · have hq1 : q.1 ≠ 0 := by
      intro hq1
      rcases hq with hq | hq
      · exact hq hq1
      · apply hq
        have : p.1 * q.2 = 0 := by rw [hq1] at hD; linear_combination hD
        exact (mul_eq_zero.1 this).resolve_left hp
    refine ⟨q.1 / p.1, div_ne_zero hq1 hp, by rw [div_mul_cancel₀ _ hp], ?_⟩
    rw [div_mul_eq_mul_div, eq_div_iff hp]
    linear_combination hD
  · have hq2 : q.2 ≠ 0 := by
      intro hq2
      rcases hq with hq | hq
      · apply hq
        have : p.2 * q.1 = 0 := by rw [hq2] at hD; linear_combination -hD
        exact (mul_eq_zero.1 this).resolve_left hp
      · exact hq hq2
    refine ⟨q.2 / p.2, div_ne_zero hq2 hp, ?_, by rw [div_mul_cancel₀ _ hp]⟩
    rw [div_mul_eq_mul_div, eq_div_iff hp]
    linear_combination -hD

lemma half_ne (m : ℤ) : (m : ℝ) ≠ 1 / 2 := by
  intro h
  have : ((2 * m : ℤ) : ℝ) = 1 := by push_cast; linarith
  have : 2 * m = 1 := by exact_mod_cast this
  omega

lemma mhalf_ne (m : ℤ) : (m : ℝ) ≠ -(1 / 2) := by
  intro h
  have : ((2 * m : ℤ) : ℝ) = -1 := by push_cast; linarith
  have : 2 * m = -1 := by exact_mod_cast this
  omega

end SB285183

open SB285183 in
theorem OMA.solution : type_of% @OMA.S_mo_285183.main := by
  have h2 : Irrational (√2) := irrational_sqrt_two
  have h3 : Irrational (√3) := by simpa using Nat.prime_three.irrational_sqrt
  have F1 : FreeAddAction ℤ ℂ affTranslate := by
    refine ⟨fun x => by simp [affTranslate], fun g h x => by simp [affTranslate]; ring,
      fun g x e => ?_⟩
    simpa [affTranslate] using e
  have F2 : FreeAddAction ℤ EllCurve ellSqrt2Action := by
    refine free_of _ (fun n => (((n : ℂ) * ((√2 : ℝ) : ℂ) : ℂ) : Q))
      (fun g x => by rw [ellSqrt2Action, φ_add, φ_mk]) (by simp) (fun g h => ?_) (fun g e => ?_)
    · rw [← QuotientAddGroup.mk_add]; congr 1; push_cast; ring
    · obtain ⟨⟨m, hm⟩, -⟩ := (memL _).1 e
      simp at hm
      exact int_sqrt h2 hm
  have F3 : FreeAddAction (ℤ × ℤ) EllCurve ellZ2Action := by
    refine free_of _ (fun v => (((v.1 : ℂ) * ((√2 : ℝ) : ℂ) +
        (v.2 : ℂ) * ((√3 : ℝ) : ℂ) * Complex.I : ℂ) : Q))
      (fun g x => by rw [ellZ2Action, φ_add, φ_mk]) (by simp) (fun g h => ?_) (fun g e => ?_)
    · rw [← QuotientAddGroup.mk_add]; congr 1; simp only [Prod.fst_add, Prod.snd_add]; push_cast; ring
    · obtain ⟨⟨m, hm⟩, ⟨k, hk⟩⟩ := (memL _).1 e
      simp at hm hk
      exact Prod.ext (int_sqrt h2 hm) (int_sqrt h3 hk)
  refine ⟨⟨F1, graph_inj F1, orbit_iff _, bij F1, notqc⟩, ⟨?_, ?_, ?_⟩,
    ⟨F2, graph_inj F2, orbit_iff _, bij F2, notqc⟩, ⟨F3, graph_inj F3, notqc⟩, ?_, ?_, ?_, ?_⟩
  · -- four 2-torsion points
    let z : Fin 4 → ℂ := ![0, 1 / 2, Complex.I / 2, 1 / 2 + Complex.I / 2]
    refine ⟨fun i => ellMk (z i), fun i j e => ?_, fun i => ?_⟩
    · have := Quotient.exact e
      obtain ⟨⟨m, hm⟩, ⟨k, hk⟩⟩ := this
      fin_cases i <;> fin_cases j <;> simp [z] at hm hk ⊢ <;>
        first
        | exact half_ne m hm.symm
        | exact mhalf_ne m hm.symm
        | exact half_ne k hk.symm
        | exact mhalf_ne k hk.symm
        | exact half_ne m (by linarith)
        | exact mhalf_ne m (by linarith)
        | exact half_ne k (by linarith)
        | exact mhalf_ne k (by linarith)
    · apply φ_inj
      rw [φ_nsmul, φ_zero, φ_mk, ← QuotientAddGroup.mk_nsmul, memL]
      fin_cases i
      · exact ⟨⟨0, by simp [z]⟩, ⟨0, by simp [z]⟩⟩
      · exact ⟨⟨1, by norm_num [z]⟩, ⟨0, by simp [z]⟩⟩
      · exact ⟨⟨0, by simp [z]⟩, ⟨1, by norm_num [z]⟩⟩
      · exact ⟨⟨1, by norm_num [z]⟩, ⟨1, by norm_num [z]⟩⟩
  · intro z hz
    have : (2 : ℂ) * z = 0 := by linear_combination hz
    simpa using this
  · intro z hz
    exact mul_self_eq_one_iff.1 hz
  · intro M
    by_cases hc : M.c = 0
    · have ha : M.a ≠ 0 := fun ha => M.det_ne_zero (by rw [ha, hc]; ring)
      exact ⟨(1, 0), Or.inl one_ne_zero, M.a, ha, by simp [mobiusVec], by simp [mobiusVec, hc]⟩
    · obtain ⟨l, hl⟩ := exists_quadratic_eq_zero (a := (1 : ℂ)) (b := -(M.a + M.d))
        (c := M.a * M.d - M.b * M.c) one_ne_zero (IsAlgClosed.exists_eq_mul_self _)
      have hl0 : l ≠ 0 := by
        intro h0; apply M.det_ne_zero; rw [h0] at hl; linear_combination hl
      refine ⟨(l - M.d, M.c), Or.inr hc, l, hl0, ?_, ?_⟩
      · simp only [mobiusVec]; linear_combination -hl
      · simp only [mobiusVec]; ring
  · intro M p₁ p₂ p₃ n1 n2 n3 h12 h13 h23 e1 e2 e3 p hp
    have D12 := ndet p₁ p₂ n1 n2 h12
    have D13 := ndet p₁ p₃ n1 n3 h13
    have D23 := ndet p₂ p₃ n2 n3 h23
    obtain ⟨l1, hl1, e11, e12⟩ := e1
    obtain ⟨l2, hl2, e21, e22⟩ := e2
    obtain ⟨l3, hl3, e31, e32⟩ := e3
    obtain ⟨x1, y1⟩ := p₁
    obtain ⟨x2, y2⟩ := p₂
    obtain ⟨x3, y3⟩ := p₃
    obtain ⟨x, y⟩ := p
    simp only [mobiusVec] at e11 e12 e21 e22 e31 e32 D12 D13 D23 ⊢
    have E1 : (x3 * y2 - y3 * x2) * (l1 - l3) * x1 + (x1 * y3 - y1 * x3) * (l2 - l3) * x2 = 0 := by
      linear_combination (-(x3 * y2 - y3 * x2)) * e11 + (-(x1 * y3 - y1 * x3)) * e21 +
        (x1 * y2 - y1 * x2) * e31
    have E2 : (x3 * y2 - y3 * x2) * (l1 - l3) * y1 + (x1 * y3 - y1 * x3) * (l2 - l3) * y2 = 0 := by
      linear_combination (-(x3 * y2 - y3 * x2)) * e12 + (-(x1 * y3 - y1 * x3)) * e22 +
        (x1 * y2 - y1 * x2) * e32
    have U : ((x3 * y2 - y3 * x2) * (l1 - l3)) * (x1 * y2 - y1 * x2) = 0 := by
      linear_combination y2 * E1 - x2 * E2
    have V : ((x1 * y3 - y1 * x3) * (l2 - l3)) * (x1 * y2 - y1 * x2) = 0 := by
      linear_combination x1 * E2 - y1 * E1
    have D32 : x3 * y2 - y3 * x2 ≠ 0 := by
      intro h; apply D23; linear_combination -h
    have hl13 : l1 = l3 := by
      have := (mul_eq_zero.1 ((mul_eq_zero.1 U).resolve_right D12)).resolve_left D32
      exact sub_eq_zero.1 this
    have hl23 : l2 = l3 := by
      have := (mul_eq_zero.1 ((mul_eq_zero.1 V).resolve_right D12)).resolve_left D13
      exact sub_eq_zero.1 this
    rw [hl13] at e11 e12
    rw [hl23] at e21 e22
    refine ⟨l3, hl3, ?_, ?_⟩
    · have : (x1 * y2 - y1 * x2) * (M.a * x + M.b * y - l3 * x) = 0 := by
        linear_combination (x * y2 - y * x2) * e11 + (x1 * y - y1 * x) * e21
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left D12)
    · have : (x1 * y2 - y1 * x2) * (M.c * x + M.d * y - l3 * y) = 0 := by
        linear_combination (x * y2 - y * x2) * e12 + (x1 * y - y1 * x) * e22
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left D12)
  · classical
    intro S a _ hS
    apply φ_inj
    rw [φ_nsmul, φ_zero]
    have finj : Function.Injective (fun x => ellAdd x a) := fun x y h => φ_inj (by
      have := congrArg φ h; simp only [φ_add] at this; exact add_right_cancel this)
    have himg : S.image (fun x => ellAdd x a) = S :=
      Finset.eq_of_subset_of_card_le (fun y hy => by
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy; exact hS x hx)
        (by rw [Finset.card_image_of_injective _ finj])
    have hsum : ∑ x ∈ S, φ (ellAdd x a) = ∑ x ∈ S, φ x := by
      rw [← Finset.sum_image (fun x _ y _ h => finj h), himg]
    simp only [φ_add, Finset.sum_add_distrib, Finset.sum_const] at hsum
    exact add_left_cancel (a := ∑ x ∈ S, φ x) (by rw [add_zero]; exact hsum)
  · intro N hN a ha
    have h := congrArg φ ha
    rw [φ_nsmul, φ_zero] at h
    obtain ⟨z, rfl⟩ : ∃ z, a = ellMk z := ⟨_, (Quotient.out_eq a).symm⟩
    change N • (z : Q) = 0 at h
    rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul, memL] at h
    obtain ⟨⟨m, hm⟩, ⟨k, hk⟩⟩ := h
    simp at hm hk
    have hN0 : (N : ℤ) ≠ 0 := by exact_mod_cast hN.ne'
    have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    have jm0 := Int.emod_nonneg m hN0
    have jm1 := Int.emod_lt_of_pos m (by exact_mod_cast hN : (0 : ℤ) < N)
    have km0 := Int.emod_nonneg k hN0
    have km1 := Int.emod_lt_of_pos k (by exact_mod_cast hN : (0 : ℤ) < N)
    have dm : m % N + N * (m / N) = m := by rw [mul_comm]; exact Int.emod_add_ediv_mul m N
    have dk : k % N + N * (k / N) = k := by rw [mul_comm]; exact Int.emod_add_ediv_mul k N
    refine ⟨⟨(m % N).toNat, by omega⟩, ⟨(k % N).toNat, by omega⟩, ?_⟩
    apply Quotient.sound
    have cj : (((m % N).toNat : ℕ) : ℝ) = ((m % N : ℤ) : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg jm0]
    have ck : (((k % N).toNat : ℕ) : ℝ) = ((k % N : ℤ) : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg km0]
    have dm' : ((m % N : ℤ) : ℝ) + (N : ℝ) * ((m / N : ℤ) : ℝ) = m := by exact_mod_cast dm
    have dk' : ((k % N : ℤ) : ℝ) + (N : ℝ) * ((k / N : ℤ) : ℝ) = k := by exact_mod_cast dk
    have e : (((m % N).toNat : ℕ) : ℂ) / (N : ℂ) + (((k % N).toNat : ℕ) : ℂ) / (N : ℂ) * Complex.I
        = ((((m % N).toNat : ℕ) / N : ℝ) : ℂ) + ((((k % N).toNat : ℕ) / N : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    show GaussianLattice (z - _)
    rw [e]
    refine ⟨⟨m / N, ?_⟩, ⟨k / N, ?_⟩⟩
    · simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
      rw [cj]
      field_simp
      linarith
    · simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
        Complex.ofReal_re, Complex.I_re, Complex.I_im, mul_zero, zero_mul, mul_one, zero_add]
      rw [ck]
      field_simp
      linarith
