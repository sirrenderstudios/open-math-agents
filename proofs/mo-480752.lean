-- Upstream: statements/mo-480752.lean (declaration OMA.S_mo_480752.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_480752
import Mathlib

open OMA.S_mo_480752

theorem OMA.aux1 {r : ℕ} (f : Fin r → ℕ) : finSum f = ∑ i : Fin r, f i := by
  have h : ∀ (k : ℕ) (hk : k ≤ r),
      finSumAux f k hk = ∑ i : Fin k, f ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ := by
    intro k
    induction k with
    | zero => intro hk; simp [finSumAux]
    | succ k ih =>
      intro hk
      rw [Fin.sum_univ_castSucc]
      simp only [finSumAux]
      rw [ih]
      rfl
  exact h r le_rfl

theorem OMA.aux2 (F : FusionRing) (A : Fin F.rank) (h : AdjointProp F A) :
    ¬ Invertible F A ∧ finSum (fun k => F.N A A k) ≥ 2 ∧
      ∀ (G : GradingGroup) (g : FusionGrading F G), g.deg A = G.one := by
  obtain ⟨hne, hd, hN⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro hI
    have h1 := hI A
    rw [hd, if_neg hne] at h1
    omega
  · rw [OMA.aux1]
    have h1 : F.N A A F.unit = 1 := by
      rw [F.frobenius_right, hd, F.unit_mul_left, if_pos rfl]
    have h2 := Finset.sum_le_sum_of_subset (f := fun k => F.N A A k)
      (Finset.subset_univ {A, F.unit})
    rw [Finset.sum_pair hne] at h2
    have h3 : F.N A A A + F.N A A F.unit ≤ ∑ k, F.N A A k := h2
    omega
  · intro G g
    have h := g.deg_mul A A A (by omega)
    calc g.deg A = G.mul G.one (g.deg A) := (G.one_mul _).symm
      _ = G.mul (G.mul (G.inv (g.deg A)) (g.deg A)) (g.deg A) := by rw [G.inv_mul_cancel]
      _ = G.mul (G.inv (g.deg A)) (G.mul (g.deg A) (g.deg A)) := G.mul_assoc _ _ _
      _ = G.mul (G.inv (g.deg A)) (g.deg A) := by rw [h]
      _ = G.one := G.inv_mul_cancel _

theorem OMA.aux3 (x n : ℕ) (hn : 0 < n) :
    x % n < n ∧ (x < 2 * n → (x % n = x ∨ x % n + n = x)) := by
  refine ⟨Nat.mod_lt _ hn, fun h => ?_⟩
  by_cases hx : x < n
  · left; exact Nat.mod_eq_of_lt hx
  · right
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

theorem OMA.aux8 (r m0 m0' : ℕ) (F G : ℕ → ℕ) (h0 : m0 < r) (h0' : m0' < r)
    (hF : ∀ m, m < r → m ≠ m0 → F m = 0) (hG : ∀ m, m < r → m ≠ m0' → G m = 0)
    (h : F m0 = G m0') :
    ∑ m ∈ Finset.range r, F m = ∑ m ∈ Finset.range r, G m := by
  rw [Finset.sum_eq_single m0 (fun m hm hne => hF m (Finset.mem_range.1 hm) hne)
      (fun h => absurd (Finset.mem_range.2 h0) h),
    Finset.sum_eq_single m0' (fun m hm hne => hG m (Finset.mem_range.1 hm) hne)
      (fun h => absurd (Finset.mem_range.2 h0') h), h]

-- cyclic ring
def OMA.aux10 (n a b c : ℕ) : ℕ := if (a + b) % n = c then 1 else 0

theorem OMA.aux11 (n a : ℕ) (hn : 0 < n) (ha : a < n) : (n - (n - a) % n) % n = a := by
  have e1 := OMA.aux3 (n - a) n hn
  have e2 := OMA.aux3 (n - (n - a) % n) n hn
  omega

theorem OMA.aux12 (n b c : ℕ) (hn : 0 < n) (hb : b < n) (hc : c < n) :
    OMA.aux10 n 0 b c = if b = c then 1 else 0 := by
  have e1 := OMA.aux3 (0 + b) n hn
  unfold OMA.aux10
  split_ifs <;> omega

theorem OMA.aux13 (n a c : ℕ) (hn : 0 < n) (ha : a < n) (hc : c < n) :
    OMA.aux10 n a 0 c = if a = c then 1 else 0 := by
  have e1 := OMA.aux3 (a + 0) n hn
  unfold OMA.aux10
  split_ifs <;> omega

theorem OMA.aux14 (n a b c : ℕ) (hn : 0 < n) (ha : a < n) (hb : b < n) (hc : c < n) :
    OMA.aux10 n a b c = OMA.aux10 n ((n - a) % n) c b := by
  have e1 := OMA.aux3 (a + b) n hn
  have e2 := OMA.aux3 (n - a) n hn
  have e3 := OMA.aux3 ((n - a) % n + c) n hn
  unfold OMA.aux10
  split_ifs <;> omega

theorem OMA.aux15 (n a b c : ℕ) (hn : 0 < n) (ha : a < n) (hb : b < n) (hc : c < n) :
    OMA.aux10 n a b c = OMA.aux10 n c ((n - b) % n) a := by
  have e1 := OMA.aux3 (a + b) n hn
  have e2 := OMA.aux3 (n - b) n hn
  have e3 := OMA.aux3 (c + (n - b) % n) n hn
  unfold OMA.aux10
  split_ifs <;> omega

theorem OMA.aux16 (n a c : ℕ) (hn : 0 < n) (ha : a < n) (hc : c < n) :
    OMA.aux10 n a ((n - a) % n) c = if c = 0 then 1 else 0 := by
  have e2 := OMA.aux3 (n - a) n hn
  have e3 := OMA.aux3 (a + (n - a) % n) n hn
  unfold OMA.aux10
  split_ifs <;> omega

theorem OMA.aux17 (n a b c l : ℕ) (hn : 0 < n) (ha : a < n) (hb : b < n) (hc : c < n)
    (hl : l < n) :
    ∑ m ∈ Finset.range n, OMA.aux10 n a b m * OMA.aux10 n m c l =
      ∑ m ∈ Finset.range n, OMA.aux10 n a m l * OMA.aux10 n b c m := by
  have e1 := OMA.aux3 (a + b) n hn
  have e2 := OMA.aux3 (b + c) n hn
  have e3 := OMA.aux3 ((a + b) % n + c) n hn
  have e4 := OMA.aux3 (a + (b + c) % n) n hn
  refine OMA.aux8 n ((a + b) % n) ((b + c) % n) _ _ e1.1 e2.1 ?_ ?_ ?_
  · intro m hm hne
    simp only [OMA.aux10]
    split_ifs <;> omega
  · intro m hm hne
    simp only [OMA.aux10]
    split_ifs <;> omega
  · simp only [OMA.aux10]
    split_ifs <;> omega

def OMA.aux40 (n : ℕ) (hn : n ≥ 1) : FusionRing where
  rank := n
  unit := ⟨0, hn⟩
  dual := cyclicDual n
  N := cyclicN n
  dual_dual := fun i => Fin.ext (OMA.aux11 n i.val hn i.isLt)
  dual_unit := Fin.ext (by show (n - 0) % n = 0; simp)
  unit_mul_left := fun j k =>
    (OMA.aux12 n j.val k.val hn j.isLt k.isLt).trans (by simp only [Fin.ext_iff])
  unit_mul_right := fun i k =>
    (OMA.aux13 n i.val k.val hn i.isLt k.isLt).trans (by simp only [Fin.ext_iff])
  assoc := fun i j c l => by
    rw [OMA.aux1, OMA.aux1]
    exact (Fin.sum_univ_eq_sum_range
      (fun m => OMA.aux10 n i.val j.val m * OMA.aux10 n m c.val l.val) n).trans
      ((OMA.aux17 n i.val j.val c.val l.val hn i.isLt j.isLt c.isLt l.isLt).trans
      (Fin.sum_univ_eq_sum_range
        (fun m => OMA.aux10 n i.val m l.val * OMA.aux10 n j.val c.val m) n).symm)
  frobenius_left := fun i j k => OMA.aux14 n i.val j.val k.val hn i.isLt j.isLt k.isLt
  frobenius_right := fun i j k => OMA.aux15 n i.val j.val k.val hn i.isLt j.isLt k.isLt

theorem OMA.aux41 (n : ℕ) (hn : n ≥ 1) : Pointed (OMA.aux40 n hn) := by
  intro (i : Fin n) (k : Fin n)
  show OMA.aux10 n i.val ((n - i.val) % n) k.val = if k = (⟨0, hn⟩ : Fin n) then 1 else 0
  exact (OMA.aux16 n i.val k.val hn i.isLt k.isLt).trans (by simp only [Fin.ext_iff])

-- Tambara-Yamagami ring
def OMA.aux30 (n a b c : ℕ) : ℕ :=
  if a < n then
    if b < n then
      if c < n ∧ (a + b) % n = c then 1 else 0
    else
      if c = n then 1 else 0
  else
    if b < n then
      if c = n then 1 else 0
    else
      if c < n then 1 else 0

def OMA.aux31 (n a : ℕ) : ℕ := if a < n then (n - a) % n else n

theorem OMA.aux32 (n : ℕ) (i : Fin (n + 1)) : (tyDual n i).val = OMA.aux31 n i.val := by
  unfold tyDual OMA.aux31
  split_ifs <;> rfl

theorem OMA.aux33 (n a : ℕ) (hn : 0 < n) (ha : a ≤ n) : OMA.aux31 n (OMA.aux31 n a) = a := by
  have e1 := OMA.aux3 (n - a) n hn
  have e2 := OMA.aux3 (n - (n - a) % n) n hn
  unfold OMA.aux31
  split_ifs <;> omega

theorem OMA.aux34 (n b c : ℕ) (hn : 0 < n) (hb : b ≤ n) (hc : c ≤ n) :
    OMA.aux30 n 0 b c = if b = c then 1 else 0 := by
  have e1 := OMA.aux3 (0 + b) n hn
  unfold OMA.aux30
  split_ifs <;> omega

theorem OMA.aux35 (n a c : ℕ) (hn : 0 < n) (ha : a ≤ n) (hc : c ≤ n) :
    OMA.aux30 n a 0 c = if a = c then 1 else 0 := by
  have e1 := OMA.aux3 (a + 0) n hn
  unfold OMA.aux30
  split_ifs <;> omega

theorem OMA.aux36 (n a b c : ℕ) (hn : 0 < n) (ha : a ≤ n) (hb : b ≤ n) (hc : c ≤ n) :
    OMA.aux30 n a b c = OMA.aux30 n (OMA.aux31 n a) c b := by
  have e1 := OMA.aux3 (a + b) n hn
  have e2 := OMA.aux3 (n - a) n hn
  have e3 := OMA.aux3 ((n - a) % n + c) n hn
  unfold OMA.aux30 OMA.aux31
  split_ifs <;> omega

theorem OMA.aux37 (n a b c : ℕ) (hn : 0 < n) (ha : a ≤ n) (hb : b ≤ n) (hc : c ≤ n) :
    OMA.aux30 n a b c = OMA.aux30 n c (OMA.aux31 n b) a := by
  have e1 := OMA.aux3 (a + b) n hn
  have e2 := OMA.aux3 (n - b) n hn
  have e3 := OMA.aux3 (c + (n - b) % n) n hn
  unfold OMA.aux30 OMA.aux31
  split_ifs <;> omega

theorem OMA.aux38 (n a : ℕ) (hn : 0 < n) (ha : a ≤ n) (h : OMA.aux30 n a a a ≥ 1) : a = 0 := by
  have e1 := OMA.aux3 (a + a) n hn
  unfold OMA.aux30 at h
  split_ifs at h <;> omega

theorem OMA.aux39 (n a b c l : ℕ) (hn : 0 < n) (ha : a ≤ n) (hb : b ≤ n) (hc : c ≤ n)
    (hl : l ≤ n) :
    ∑ m ∈ Finset.range (n + 1), OMA.aux30 n a b m * OMA.aux30 n m c l =
      ∑ m ∈ Finset.range (n + 1), OMA.aux30 n a m l * OMA.aux30 n b c m := by
  by_cases ha' : a < n <;> by_cases hb' : b < n <;> by_cases hc' : c < n
  · refine OMA.aux8 (n + 1) ((a + b) % n) ((b + c) % n) _ _ (Nat.lt_succ_of_lt (Nat.mod_lt (a + b) hn)) (Nat.lt_succ_of_lt (Nat.mod_lt (b + c) hn)) ?_ ?_ ?_
    · intro m hm hne
      simp only [OMA.aux30, ha', hb', hc', if_true, if_false, true_and, and_true, lt_irrefl, false_and]
      split_ifs <;> omega
    · intro m hm hne
      simp only [OMA.aux30, ha', hb', hc', if_true, if_false, true_and, and_true, lt_irrefl, false_and]
      split_ifs <;> omega
    · have e1 := OMA.aux3 (a + b) n hn
      have e2 := OMA.aux3 (b + c) n hn
      have e3 := OMA.aux3 ((a + b) % n + c) n hn
      have e4 := OMA.aux3 (a + (b + c) % n) n hn
      simp only [OMA.aux30, ha', hb', hc', if_true, if_false, true_and, and_true, lt_irrefl, false_and]
      split_ifs <;> omega
  · refine OMA.aux8 (n + 1) ((a + b) % n) (n) _ _ (Nat.lt_succ_of_lt (Nat.mod_lt (a + b) hn)) (Nat.lt_succ_self n) ?_ ?_ ?_
    · intro m hm hne
      simp only [OMA.aux30, ha', hb', hc', if_true, if_false, true_and, and_true, lt_irrefl, false_and]
      split_ifs <;> omega
    · intro m hm hne
      simp only [OMA.aux30, ha', hb', hc', if_true, if_false, true_and, and_true, lt_irrefl, false_and]
      split_ifs <;> omega
    · have e1 := OMA.aux3 (a + b) n hn
      simp only [OMA.aux30, ha', hb', hc', if_true, if_false, true_and, and_true, lt_irrefl, false_and]
      split_ifs <;> omega
  · refine OMA.aux8 (n + 1) (n) (n) _ _ (Nat.lt_succ_self n) (Nat.lt_succ_self n) ?_ ?_ ?_
    · intro m hm hne
      simp only [OMA.aux30, ha', hb', hc', if_true, if_false, true_and, and_true, lt_irrefl, false_and]
      split_ifs <;> omega
    · intro m hm hne
      simp only [OMA.aux30, ha', hb', hc', if_true, if_false, true_and, and_true, lt_irrefl, false_and]
      split_ifs <;> omega
    · simp only [OMA.aux30, ha', hb', hc', if_true, if_false, true_and, and_true, lt_irrefl, false_and]
      split_ifs <;> omega
  · refine OMA.aux8 (n + 1) (n) ((l + n - a) % n) _ _ (Nat.lt_succ_self n) (Nat.lt_succ_of_lt (Nat.mod_lt (l + n - a) hn)) ?_ ?_ ?_
    · intro m hm hne
      simp only [OMA.aux30, ha', hb', hc', if_true, if_false, true_and, and_true, lt_irrefl, false_and]
      split_ifs <;> omega
    · intro m hm hne
      have f1 := OMA.aux3 (a + m) n hn
      have e5 := OMA.aux3 (l + n - a) n hn
      simp only [OMA.aux30, ha', hb', hc', if_true, if_false, true_and, and_true, lt_irrefl, false_and]
      split_ifs <;> omega
    · have e5 := OMA.aux3 (l + n - a) n hn
      have e7 := OMA.aux3 (a + (l + n - a) % n) n hn
      simp only [OMA.aux30, ha', hb', hc', if_true, if_false, true_and, and_true, lt_irrefl, false_and]
      split_ifs <;> omega
  · refine OMA.aux8 (n + 1) (n) ((b + c) % n) _ _ (Nat.lt_succ_self n) (Nat.lt_succ_of_lt (Nat.mod_lt (b + c) hn)) ?_ ?_ ?_
    · intro m hm hne
      simp only [OMA.aux30, ha', hb', hc', if_true, if_false, true_and, and_true, lt_irrefl, false_and]
      split_ifs <;> omega
    · intro m hm hne
      simp only [OMA.aux30, ha', hb', hc', if_true, if_false, true_and, and_true, lt_irrefl, false_and]
      split_ifs <;> omega
    · have e2 := OMA.aux3 (b + c) n hn
      simp only [OMA.aux30, ha', hb', hc', if_true, if_false, true_and, and_true, lt_irrefl, false_and]
      split_ifs <;> omega
  · refine OMA.aux8 (n + 1) (n) (n) _ _ (Nat.lt_succ_self n) (Nat.lt_succ_self n) ?_ ?_ ?_
    · intro m hm hne
      simp only [OMA.aux30, ha', hb', hc', if_true, if_false, true_and, and_true, lt_irrefl, false_and]
      split_ifs <;> omega
    · intro m hm hne
      simp only [OMA.aux30, ha', hb', hc', if_true, if_false, true_and, and_true, lt_irrefl, false_and]
      split_ifs <;> omega
    · simp only [OMA.aux30, ha', hb', hc', if_true, if_false, true_and, and_true, lt_irrefl, false_and]
      split_ifs <;> omega
  · refine OMA.aux8 (n + 1) ((l + n - c) % n) (n) _ _ (Nat.lt_succ_of_lt (Nat.mod_lt (l + n - c) hn)) (Nat.lt_succ_self n) ?_ ?_ ?_
    · intro m hm hne
      have f2 := OMA.aux3 (m + c) n hn
      have e6 := OMA.aux3 (l + n - c) n hn
      simp only [OMA.aux30, ha', hb', hc', if_true, if_false, true_and, and_true, lt_irrefl, false_and]
      split_ifs <;> omega
    · intro m hm hne
      simp only [OMA.aux30, ha', hb', hc', if_true, if_false, true_and, and_true, lt_irrefl, false_and]
      split_ifs <;> omega
    · have e6 := OMA.aux3 (l + n - c) n hn
      have e8 := OMA.aux3 ((l + n - c) % n + c) n hn
      simp only [OMA.aux30, ha', hb', hc', if_true, if_false, true_and, and_true, lt_irrefl, false_and]
      split_ifs <;> omega
  · refine Finset.sum_congr rfl (fun m _ => ?_)
    simp only [OMA.aux30, ha', hb', hc', if_true, if_false, true_and, and_true, lt_irrefl, false_and]
    split_ifs <;> omega

def OMA.aux45 (n : ℕ) (hn : n ≥ 1) : FusionRing where
  rank := n + 1
  unit := ⟨0, Nat.zero_lt_succ n⟩
  dual := tyDual n
  N := tyN n
  dual_dual := fun i => Fin.ext (by
    rw [OMA.aux32, OMA.aux32]
    exact OMA.aux33 n i.val hn (Nat.le_of_lt_succ i.isLt))
  dual_unit := Fin.ext (by
    rw [OMA.aux32]
    show OMA.aux31 n 0 = 0
    have hn' : 0 < n := hn
    simp [OMA.aux31, hn'])
  unit_mul_left := fun j k =>
    (OMA.aux34 n j.val k.val hn (Nat.le_of_lt_succ j.isLt) (Nat.le_of_lt_succ k.isLt)).trans
      (by simp only [Fin.ext_iff])
  unit_mul_right := fun i k =>
    (OMA.aux35 n i.val k.val hn (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ k.isLt)).trans
      (by simp only [Fin.ext_iff])
  assoc := fun i j c l => by
    rw [OMA.aux1, OMA.aux1]
    exact (Fin.sum_univ_eq_sum_range
      (fun m => OMA.aux30 n i.val j.val m * OMA.aux30 n m c.val l.val) (n + 1)).trans
      ((OMA.aux39 n i.val j.val c.val l.val hn (Nat.le_of_lt_succ i.isLt)
        (Nat.le_of_lt_succ j.isLt) (Nat.le_of_lt_succ c.isLt) (Nat.le_of_lt_succ l.isLt)).trans
      (Fin.sum_univ_eq_sum_range
        (fun m => OMA.aux30 n i.val m l.val * OMA.aux30 n j.val c.val m) (n + 1)).symm)
  frobenius_left := fun i j k => by
    show OMA.aux30 n i.val j.val k.val = OMA.aux30 n (tyDual n i).val k.val j.val
    rw [OMA.aux32]
    exact OMA.aux36 n i.val j.val k.val hn (Nat.le_of_lt_succ i.isLt)
      (Nat.le_of_lt_succ j.isLt) (Nat.le_of_lt_succ k.isLt)
  frobenius_right := fun i j k => by
    show OMA.aux30 n i.val j.val k.val = OMA.aux30 n k.val (tyDual n j).val i.val
    rw [OMA.aux32]
    exact OMA.aux37 n i.val j.val k.val hn (Nat.le_of_lt_succ i.isLt)
      (Nat.le_of_lt_succ j.isLt) (Nat.le_of_lt_succ k.isLt)

-- SU(2)_k
def OMA.aux20 (k a b m : ℕ) : ℕ :=
  if a + b ≥ m ∧ b + m ≥ a ∧ m + a ≥ b ∧ a + b + m ≤ 2 * k ∧ (a + b + m) % 2 = 0 then 1 else 0

theorem OMA.aux21 (a b c d : ℕ) : ∃ lo : ℕ, a ≤ b + lo ∧ b ≤ a + lo ∧ c ≤ d + lo ∧ d ≤ c + lo ∧
    (lo + b = a ∨ lo + a = b ∨ lo + d = c ∨ lo + c = d) :=
  ⟨max (max (a - b) (b - a)) (max (c - d) (d - c)), by omega⟩

theorem OMA.aux23 (p q : Prop) [Decidable p] [Decidable q] :
    (if p then 1 else 0) * (if q then 1 else 0) = if p ∧ q then (1 : ℕ) else 0 := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

theorem OMA.aux22 (k i j c l : ℕ) :
    ∑ m ∈ Finset.range (k + 1), OMA.aux20 k i j m * OMA.aux20 k m c l =
      ∑ m ∈ Finset.range (k + 1), OMA.aux20 k i m l * OMA.aux20 k j c m := by
  obtain ⟨lo, h1, h2, h3, h4, h5⟩ := OMA.aux21 i j c l
  obtain ⟨lo', g1, g2, g3, g4, g5⟩ := OMA.aux21 i l j c
  simp only [OMA.aux20, OMA.aux23, ← Finset.card_filter]
  apply Finset.card_nbij' (fun m => m + lo' - lo) (fun m => m + lo - lo')
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_coe] at hm ⊢
    omega
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_coe] at hm ⊢
    omega
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_coe] at hm ⊢
    omega
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_coe] at hm ⊢
    omega

def OMA.aux50 (k : ℕ) : FusionRing where
  rank := k + 1
  unit := ⟨0, Nat.zero_lt_succ k⟩
  dual := fun i => i
  N := su2N k
  dual_dual := fun _ => rfl
  dual_unit := rfl
  unit_mul_left := fun j m => by
    have hj := j.isLt
    have hm := m.isLt
    show OMA.aux20 k 0 j.val m.val = _
    simp only [OMA.aux20, Fin.ext_iff]
    split_ifs <;> omega
  unit_mul_right := fun i m => by
    have hi := i.isLt
    have hm := m.isLt
    show OMA.aux20 k i.val 0 m.val = _
    simp only [OMA.aux20, Fin.ext_iff]
    split_ifs <;> omega
  assoc := fun i j c l => by
    rw [OMA.aux1, OMA.aux1]
    exact (Fin.sum_univ_eq_sum_range
      (fun m => OMA.aux20 k i.val j.val m * OMA.aux20 k m c.val l.val) (k + 1)).trans
      ((OMA.aux22 k i.val j.val c.val l.val).trans
      (Fin.sum_univ_eq_sum_range
        (fun m => OMA.aux20 k i.val m l.val * OMA.aux20 k j.val c.val m) (k + 1)).symm)
  frobenius_left := fun i j m => by
    show OMA.aux20 k i.val j.val m.val = OMA.aux20 k i.val m.val j.val
    simp only [OMA.aux20]
    split_ifs <;> omega
  frobenius_right := fun i j m => by
    show OMA.aux20 k i.val j.val m.val = OMA.aux20 k m.val j.val i.val
    simp only [OMA.aux20]
    split_ifs <;> omega

theorem OMA.aux24 (k a : ℕ) : OMA.aux20 k a a a ≥ 1 ↔ a % 2 = 0 ∧ 3 * a ≤ 2 * k := by
  unfold OMA.aux20
  split_ifs <;> omega

theorem OMA.aux51 (k : ℕ) (j : Fin (k + 1)) :
    AdjointProp (OMA.aux50 k) j ↔ j.val > 0 ∧ j.val % 2 = 0 ∧ 3 * j.val ≤ 2 * k := by
  have hj := j.isLt
  have key := OMA.aux24 k j.val
  constructor
  · intro h
    have h0 : j.val ≠ 0 := fun h0 => h.1 (Fin.ext h0)
    have h1 := key.1 h.2.2
    omega
  · intro h
    refine ⟨fun h0 => ?_, rfl, key.2 ⟨h.2.1, h.2.2⟩⟩
    have h1 : j.val = 0 := congrArg Fin.val h0
    omega

theorem OMA.aux54 (k : ℕ) (X : Fin (k + 1)) (hX : ¬ Invertible (OMA.aux50 k) X) :
    X.val ≠ 0 ∧ X.val ≠ k := by
  by_contra hc
  apply hX
  intro (m : Fin (k + 1))
  have hm := m.isLt
  have hx := X.isLt
  show OMA.aux20 k X.val X.val m.val = if m = (⟨0, Nat.zero_lt_succ k⟩ : Fin (k + 1)) then 1 else 0
  simp only [OMA.aux20, Fin.ext_iff]
  split_ifs <;> omega

theorem OMA.aux52 (k : ℕ) (hk : k ≥ 3) :
    StrongAdjointProp (OMA.aux50 k) (⟨2, by omega⟩ : Fin (k + 1)) := by
  refine ⟨(OMA.aux51 k _).2 ⟨?_, ?_, ?_⟩, ?_⟩
  · show (2 : ℕ) > 0
    omega
  · show (2 : ℕ) % 2 = 0
    rfl
  · show 3 * 2 ≤ 2 * k
    omega
  · intro (X : Fin (k + 1)) hX
    have h := OMA.aux54 k X hX
    have hx := X.isLt
    show OMA.aux20 k 2 X.val X.val ≥ 1
    unfold OMA.aux20
    split_ifs <;> omega

theorem OMA.aux53 (k : ℕ) (hk : k ≥ 3) (A : Fin (k + 1))
    (hA : StrongAdjointProp (OMA.aux50 k) A) : A = (⟨2, by omega⟩ : Fin (k + 1)) := by
  obtain ⟨hA1, h2⟩ := hA
  have h1 := (OMA.aux51 k A).1 hA1
  have hne : ¬ Invertible (OMA.aux50 k) (⟨1, by omega⟩ : Fin (k + 1)) := by
    intro hI
    have h3 : OMA.aux20 k 1 1 2 =
        if (⟨2, by omega⟩ : Fin (k + 1)) = ⟨0, Nat.zero_lt_succ k⟩ then 1 else 0 :=
      hI (⟨2, by omega⟩ : Fin (k + 1))
    rw [if_neg (by simp [Fin.ext_iff])] at h3
    unfold OMA.aux20 at h3
    split_ifs at h3 <;> omega
  have h5 : OMA.aux20 k A.val 1 1 ≥ 1 := h2 (⟨1, by omega⟩ : Fin (k + 1)) hne
  apply Fin.ext
  show A.val = 2
  unfold OMA.aux20 at h5
  split_ifs at h5 <;> omega

theorem OMA.aux55 (F V : FusionRing) (k : ℕ) (hV : IsSU2Verlinde k V) (e : FusionRingIso F V)
    (x0 : Fin F.rank) (hx : x0 ≠ F.unit) (hN : F.N x0 x0 x0 ≥ 1) (hr : F.rank ≤ 3) : False := by
  rcases V with ⟨rank, unit, dual, N, a1, a2, a3, a4, a5, a6, a7⟩
  obtain ⟨hrank, hu, hd, hN'⟩ := hV
  have hrank' : rank = k + 1 := hrank
  subst hrank'
  have hN2 : ∀ i j m : Fin (k + 1), N i j m = su2N k i j m := hN'
  have hu2 : unit = ⟨0, Nat.zero_lt_succ k⟩ := hu
  have hcard := Fintype.card_congr (Equiv.mk e.toFun e.invFun e.left_inv e.right_inv)
  simp only [Fintype.card_fin] at hcard
  have hy : su2N k (e.toFun x0) (e.toFun x0) (e.toFun x0) ≥ 1 := by
    rw [← hN2]
    have h9 : N (e.toFun x0) (e.toFun x0) (e.toFun x0) = F.N x0 x0 x0 := e.map_N x0 x0 x0
    rw [h9]
    exact hN
  have hy0 : (e.toFun x0).val ≠ 0 := by
    intro h0
    apply hx
    have h3 : e.toFun x0 = unit :=
      (Fin.ext h0 : e.toFun x0 = (⟨0, Nat.zero_lt_succ k⟩ : Fin (k + 1))).trans hu2.symm
    have h1 : e.toFun x0 = e.toFun F.unit := h3.trans e.map_unit.symm
    have h2 := congrArg e.invFun h1
    rw [e.left_inv, e.left_inv] at h2
    exact h2
  have hlt := (e.toFun x0).isLt
  simp only [su2N] at hy
  split_ifs at hy <;> omega

-- Rep(S3)
def OMA.aux60 : FusionRing where
  rank := 3
  unit := ⟨0, by omega⟩
  dual := fun i => i
  N := repS3N
  dual_dual := fun _ => rfl
  dual_unit := rfl
  unit_mul_left := by decide
  unit_mul_right := by decide
  assoc := by decide
  frobenius_left := by decide
  frobenius_right := by decide

theorem OMA.aux61 : ∀ X : Fin 3, X = 2 ∨ Invertible OMA.aux60 X := by
  unfold OMA.S_mo_480752.Invertible
  decide

-- rank 2
def OMA.aux70 (m : ℕ) : FusionRing where
  rank := 2
  unit := ⟨0, by omega⟩
  dual := fun i => i
  N := rank2N m
  dual_dual := fun _ => rfl
  dual_unit := rfl
  unit_mul_left := fun j k => by fin_cases j <;> fin_cases k <;> rfl
  unit_mul_right := fun i k => by fin_cases i <;> fin_cases k <;> rfl
  assoc := fun i j k l => by
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      simp [finSum, finSumAux, rank2N]
  frobenius_left := fun i j k => by fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl
  frobenius_right := fun i j k => by fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl

theorem OMA.aux71 (m : ℕ) : ∀ X : Fin 2, X = 1 ∨ Invertible (OMA.aux70 m) X := by
  intro X
  fin_cases X
  · right
    intro k
    fin_cases k <;> rfl
  · left; rfl

theorem OMA.aux72 (m : ℕ) : (1 : Fin 2) ≠ (OMA.aux70 m).unit := by
  intro h
  have h1 : (1 : ℕ) = 0 := congrArg Fin.val h
  omega

theorem OMA.solution : type_of% @OMA.S_mo_480752.main := by
  refine ⟨fun F A h => OMA.aux2 F A h, fun F hP A hA => (OMA.aux2 F A hA).1 (hP A), ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · intro n hn
    exact ⟨OMA.aux40 n hn, ⟨rfl, rfl, fun _ => rfl, fun _ _ _ => rfl⟩, OMA.aux41 n hn,
      fun A hA => (OMA.aux2 _ A hA).1 (OMA.aux41 n hn A)⟩
  · intro n hn
    refine ⟨OMA.aux45 n hn, ⟨rfl, rfl, fun _ => rfl, fun _ _ _ => rfl⟩, ?_⟩
    intro A hA
    obtain ⟨hne, hd, hN⟩ := hA
    exact hne (Fin.ext (OMA.aux38 n A.val hn (Nat.le_of_lt_succ A.isLt) hN))
  · intro k hk
    refine ⟨OMA.aux50 k, ⟨rfl, rfl, fun _ => rfl, fun _ _ _ => rfl⟩, ?_, ?_, ?_⟩
    · intro h j
      exact OMA.aux51 k j
    · intro hk2 A hA
      have h1 := (OMA.aux51 k A).1 hA
      omega
    · intro hk3 h
      exact ⟨OMA.aux52 k hk3, fun A hA => OMA.aux53 k hk3 A hA⟩
  · intro k hk6
    refine ⟨OMA.aux50 k, rfl, ⟨rfl, rfl, fun _ => rfl, fun _ _ _ => rfl⟩, ?_, ?_, ?_⟩
    · refine (OMA.aux51 k ⟨2, by omega⟩).2 ⟨?_, ?_, ?_⟩
      · show (2 : ℕ) > 0
        omega
      · show (2 : ℕ) % 2 = 0
        rfl
      · show 3 * 2 ≤ 2 * k
        omega
    · refine (OMA.aux51 k ⟨4, by omega⟩).2 ⟨?_, ?_, ?_⟩
      · show (4 : ℕ) > 0
        omega
      · show (4 : ℕ) % 2 = 0
        rfl
      · show 3 * 4 ≤ 2 * k
        omega
    · show (⟨4, by omega⟩ : Fin (k + 1)) ≠ ⟨2, by omega⟩
      intro h
      exact absurd (Fin.mk.inj_iff.1 h) (by decide)
  · refine ⟨OMA.aux60, ⟨rfl, rfl, fun _ => rfl, fun _ _ _ => rfl⟩, ⟨(2 : Fin 3), ?_⟩, ?_⟩
    · refine ⟨⟨by show (2 : Fin 3) ≠ (⟨0, by omega⟩ : Fin 3); decide, rfl, by show repS3N 2 2 2 ≥ 1; decide⟩, ?_⟩
      intro X hX
      rcases OMA.aux61 X with rfl | h
      · decide
      · exact absurd h hX
    · intro k V hV e
      exact OMA.aux55 OMA.aux60 V k hV e (2 : Fin 3) (by show (2 : Fin 3) ≠ (⟨0, by omega⟩ : Fin 3); decide) (by show repS3N 2 2 2 ≥ 1; decide) (le_refl 3)
  · intro m hm
    refine ⟨OMA.aux70 m, ⟨rfl, rfl, fun _ => rfl, fun _ _ _ => rfl⟩, ⟨(1 : Fin 2), ?_⟩, ?_⟩
    · refine ⟨⟨OMA.aux72 m, rfl, hm⟩, ?_⟩
      intro X hX
      rcases OMA.aux71 m X with rfl | h
      · exact hm
      · exact absurd h hX
    · intro k V hV e
      exact OMA.aux55 (OMA.aux70 m) V k hV e (1 : Fin 2) (OMA.aux72 m) hm (by show 2 ≤ 3; omega)
