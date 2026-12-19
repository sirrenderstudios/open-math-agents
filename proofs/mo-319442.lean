-- Upstream: statements/mo-319442.lean (declaration OMA.S_mo_319442.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_319442
import Mathlib

open OMA.S_mo_319442

namespace OMA.H_mo_319442

lemma sumFin_eq : ∀ (r : ℕ) (f : Fin r → ℤ), sumFin r f = ∑ i : Fin r, f i
  | 0, f => by simp [sumFin]
  | r + 1, f => by
    rw [sumFin, sumFin_eq r, Fin.sum_univ_castSucc]
    rfl

lemma sumRoots_nil {n : ℕ} (k : Fin n) : sumRoots ([] : List (RootVec n)) k = 0 := rfl

lemma sumRoots_cons {n : ℕ} (v : RootVec n) (l : List (RootVec n)) (k : Fin n) :
    sumRoots (v :: l) k = v k + sumRoots l k := rfl

lemma sumRoots_append {n : ℕ} (l₁ l₂ : List (RootVec n)) (k : Fin n) :
    sumRoots (l₁ ++ l₂) k = sumRoots l₁ k + sumRoots l₂ k := by
  induction l₁ with
  | nil => simp [sumRoots_nil]
  | cons v l ih => rw [List.cons_append, sumRoots_cons, sumRoots_cons, ih]; ring

lemma sumRoots_filter {n : ℕ} (p : RootVec n → Bool) (l : List (RootVec n)) (k : Fin n) :
    sumRoots l k = sumRoots (l.filter p) k + sumRoots (l.filter (fun v => !p v)) k := by
  induction l with
  | nil => simp [sumRoots_nil]
  | cons v l ih =>
    rw [List.filter_cons, List.filter_cons]
    cases hp : p v
    · simp only [Bool.not_false, if_true, Bool.false_eq_true, if_false, sumRoots_cons, ih]
      ring
    · simp only [Bool.not_true, if_true, Bool.false_eq_true, if_false, sumRoots_cons, ih]
      ring

lemma height_interval (n a b : ℕ) (hb : b < n) :
    rootHeight (intervalRoot n a b) = ((b + 1 - a : ℕ) : ℤ) := by
  rw [rootHeight, sumFin_eq]
  unfold intervalRoot
  rw [Fin.sum_univ_eq_sum_range (fun k => if a ≤ k ∧ k ≤ b then (1 : ℤ) else 0) n,
    Finset.sum_boole]
  have : (Finset.range n).filter (fun k => a ≤ k ∧ k ≤ b) = Finset.Icc a b := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    omega
  rw [this, Nat.card_Icc]

lemma from_length (n a : ℕ) : ∀ m, (posRootsAFrom n a m).length = m - a
  | 0 => by simp [posRootsAFrom]
  | m + 1 => by
    rw [posRootsAFrom]
    split_ifs with h
    · rw [List.length_cons, from_length n a m]; omega
    · rw [from_length n a m]; omega

lemma from_sum (n a : ℕ) (k : Fin n) : ∀ m,
    sumRoots (posRootsAFrom n a m) k = if a ≤ k.val then ((m - k.val : ℕ) : ℤ) else 0
  | 0 => by simp [posRootsAFrom, sumRoots_nil]
  | m + 1 => by
    rw [posRootsAFrom]
    split_ifs with h h1 h1
    · rw [sumRoots_cons, from_sum n a k m, if_pos h1]
      unfold intervalRoot
      split_ifs with h2
      · push_cast [show m + 1 - k.val = (m - k.val) + 1 by omega]
        ring
      · rw [show m + 1 - k.val = 0 by omega, show m - k.val = 0 by omega]
        simp
    · rw [sumRoots_cons, from_sum n a k m, if_neg h1]
      unfold intervalRoot
      rw [if_neg (by omega)]
      simp
    · rw [from_sum n a k m, if_pos h1, show m + 1 - k.val = 0 by omega,
        show m - k.val = 0 by omega]
    · rw [from_sum n a k m, if_neg h1]

lemma from_filter (n a : ℕ) : ∀ m, m ≤ n →
    (posRootsAFrom n a m).filter (fun v => !decide (2 ≤ rootHeight v)) =
      if a < m then [intervalRoot n a a] else []
  | 0, _ => by simp [posRootsAFrom]
  | m + 1, hm => by
    rw [posRootsAFrom]
    split_ifs with h h1 h1
    · rw [List.filter_cons, from_filter n a m (by omega), height_interval n a m (by omega)]
      by_cases hc : a = m
      · subst hc
        simp
      · have h2 : 2 ≤ ((m + 1 - a : ℕ) : ℤ) := by
          have : 2 ≤ m + 1 - a := by omega
          exact_mod_cast this
        simp [h2, show a < m by omega]
    · omega
    · omega
    · rw [from_filter n a m (by omega), if_neg (by omega)]

lemma aux_length (n : ℕ) : ∀ K, K ≤ n →
    2 * (posRootsAAux n K).length + (n - K) * (n - K + 1) = n * (n + 1)
  | 0, _ => by simp [posRootsAAux]
  | K + 1, hK => by
    have ih := aux_length n K (by omega)
    rw [posRootsAAux, List.length_append, from_length]
    obtain ⟨e, he⟩ : ∃ e, n = K + 1 + e := ⟨n - (K + 1), by omega⟩
    subst he
    rw [show K + 1 + e - K = e + 1 by omega] at ih ⊢
    rw [show K + 1 + e - (K + 1) = e by omega]
    nlinarith [ih]

lemma aux_sum (n : ℕ) (k : Fin n) : ∀ K,
    sumRoots (posRootsAAux n K) k = ((min K (k.val + 1) : ℕ) : ℤ) * ((n - k.val : ℕ) : ℤ)
  | 0 => by simp [posRootsAAux, sumRoots_nil]
  | K + 1 => by
    rw [posRootsAAux, sumRoots_append, from_sum, aux_sum n k K]
    split_ifs with h
    · rw [show min (K + 1) (k.val + 1) = min K (k.val + 1) + 1 by omega]
      push_cast
      ring
    · rw [show min (K + 1) (k.val + 1) = min K (k.val + 1) by omega]
      ring

lemma aux_filter_sum (n : ℕ) (k : Fin n) : ∀ K, K ≤ n →
    sumRoots ((posRootsAAux n K).filter (fun v => !decide (2 ≤ rootHeight v))) k =
      if k.val < K then 1 else 0
  | 0, _ => by simp [posRootsAAux, sumRoots_nil]
  | K + 1, hK => by
    rw [posRootsAAux, List.filter_append, sumRoots_append, from_filter n K n le_rfl,
      if_pos (by omega), aux_filter_sum n k K (by omega), sumRoots_cons, sumRoots_nil]
    unfold intervalRoot
    split_ifs <;> omega

lemma aux_filter_length (n : ℕ) : ∀ K, K ≤ n →
    ((posRootsAAux n K).filter (fun v => !decide (2 ≤ rootHeight v))).length = K
  | 0, _ => by simp [posRootsAAux]
  | K + 1, hK => by
    rw [posRootsAAux, List.filter_append, List.length_append, from_filter n K n le_rfl,
      if_pos (by omega), aux_filter_length n K (by omega)]
    simp
    omega

lemma pair_formula (n : ℕ) (F : ℕ → ℤ) (i : Fin n) :
    ∑ j : Fin n, F j.val * cartanAMat n j i =
      2 * F i.val - (if 0 < i.val then F (i.val - 1) else 0) -
        (if i.val + 1 < n then F (i.val + 1) else 0) := by
  simp only [cartanAMat]
  rw [Fin.sum_univ_eq_sum_range (fun j => F j * (if j = i.val then 2
    else if j + 1 = i.val ∨ i.val + 1 = j then -1 else 0)) n]
  have hpt : ∀ j, F j * (if j = i.val then (2 : ℤ)
      else if j + 1 = i.val ∨ i.val + 1 = j then -1 else 0) =
      2 * (if j = i.val then F j else 0) - (if j + 1 = i.val then F j else 0) -
        (if j = i.val + 1 then F j else 0) := by
    intro j
    by_cases h1 : j = i.val
    · subst h1
      simp [mul_comm]
    · by_cases h2 : j + 1 = i.val
      · simp [h1, h2, show j ≠ i.val + 1 by omega]
      · by_cases h3 : j = i.val + 1
        · subst h3
          simp [show ¬ (i.val + 1 + 1 = i.val) by omega]
        · simp [h1, h2, h3, show ¬ (i.val + 1 = j) by omega]
  simp only [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [Finset.sum_ite_eq' (Finset.range n) i.val F, if_pos (Finset.mem_range.mpr i.isLt)]
  rw [Finset.sum_ite_eq' (Finset.range n) (i.val + 1) F]
  simp only [Finset.mem_range]
  congr 1
  rcases Nat.eq_zero_or_pos i.val with h | h
  · rw [h]
    simp
  · obtain ⟨i', hi'⟩ : ∃ i', i.val = i' + 1 := ⟨i.val - 1, by omega⟩
    rw [hi']
    simp only [Nat.add_right_cancel_iff, Nat.add_sub_cancel]
    rw [Finset.sum_ite_eq' (Finset.range n) i' F, if_pos (Finset.mem_range.mpr (by omega)),
      if_pos (by omega)]

lemma sum_formula : ∀ n : ℕ,
    6 * ∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℤ) * ((n - k : ℕ) : ℤ) =
      (n : ℤ) * ((n : ℤ) + 1) * ((n : ℤ) + 2) := by
  have gauss : ∀ n : ℕ, 2 * ∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℤ) = (n : ℤ) * ((n : ℤ) + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      push_cast
      ring
  intro n
  induction n with
  | zero => simp
  | succ m ih =>
    have h1 : ∀ k ∈ Finset.range (m + 1), ((k + 1 : ℕ) : ℤ) * ((m + 1 - k : ℕ) : ℤ) =
        ((k + 1 : ℕ) : ℤ) * ((m - k : ℕ) : ℤ) + ((k + 1 : ℕ) : ℤ) := by
      intro k hk
      rw [Finset.mem_range] at hk
      rw [show m + 1 - k = (m - k) + 1 by omega]
      push_cast
      ring
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_range_succ (fun k =>
      ((k + 1 : ℕ) : ℤ) * ((m - k : ℕ) : ℤ)), Nat.sub_self, mul_add, mul_add, ih]
    have := gauss (m + 1)
    push_cast at this ⊢
    linarith

lemma pairF (n i : ℕ) (hi : i < n) :
    2 * (((i + 1 : ℕ) : ℤ) * ((n - i : ℕ) : ℤ)) -
      (if 0 < i then ((i - 1 + 1 : ℕ) : ℤ) * ((n - (i - 1) : ℕ) : ℤ) else 0) -
      (if i + 1 < n then ((i + 1 + 1 : ℕ) : ℤ) * ((n - (i + 1) : ℕ) : ℤ) else 0) = 2 := by
  split_ifs with h1 h2 h2
  · rw [Nat.sub_add_cancel h1]
    push_cast [Nat.cast_sub (show i ≤ n by omega), Nat.cast_sub (show i - 1 ≤ n by omega),
      Nat.cast_sub (show i + 1 ≤ n by omega), Nat.cast_pred h1]
    ring
  · have hn : n = i + 1 := by omega
    subst hn
    rw [Nat.sub_add_cancel h1]
    push_cast [Nat.cast_sub (show i ≤ i + 1 by omega), Nat.cast_sub (show i - 1 ≤ i + 1 by omega),
      Nat.cast_pred h1]
    ring
  · have hi0 : i = 0 := by omega
    subst hi0
    simp only [zero_add, Nat.sub_zero]
    push_cast [Nat.cast_sub (show 1 ≤ n by omega)]
    ring
  · have hi0 : i = 0 := by omega
    have hn : n = 1 := by omega
    subst hi0 hn
    norm_num

def CA (n : ℕ) : CartanDatum n where
  A := cartanAMat n
  diag_two := fun i => by simp [cartanAMat]
  off_nonpos := fun i j hij => by
    have : i.val ≠ j.val := Fin.val_ne_of_ne hij
    simp only [cartanAMat]
    split_ifs <;> omega
  sym_zero := fun i j h => by
    simp only [cartanAMat] at h ⊢
    split_ifs at h ⊢ <;> omega

lemma CA_pair (n : ℕ) (G : ℕ → ℤ) (i : Fin n) :
    corootPair (CA n) (fun j => G j.val) i =
      2 * G i.val - (if 0 < i.val then G (i.val - 1) else 0) -
        (if i.val + 1 < n then G (i.val + 1) else 0) := by
  rw [corootPair, sumFin_eq]
  exact pair_formula n G i

end OMA.H_mo_319442

open OMA.H_mo_319442

theorem OMA.solution : type_of% @OMA.S_mo_319442.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r C twoRho h2
    dsimp only
    have hval : ∀ i, corootPair C (twoRhoPrimeOf twoRho) i = dynkinValency C i := by
      intro i
      have h := h2 i
      simp only [corootPair, dynkinValency, sumFin_eq, twoRhoPrimeOf, rootSub,
        sumSimpleRoots] at h ⊢
      have e1 : ∑ j, (twoRho j - 1) * C.A j i = ∑ j, twoRho j * C.A j i - ∑ j, C.A j i := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl (fun j _ => by ring)
      have e2 : ∑ j, (if j = i then 0 else -C.A j i) =
          ∑ j, (-C.A j i + if j = i then 2 else 0) := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        split_ifs with hj
        · subst hj
          rw [C.diag_two]
          ring
        · ring
      rw [e1, e2, Finset.sum_add_distrib, Finset.sum_ite_eq', h]
      simp only [Finset.mem_univ, if_true, Finset.sum_neg_distrib]
      ring
    refine ⟨hval, fun i => ?_, ?_, fun i => ?_, fun i => ?_, ?_⟩
    · rw [hval]
      simp only [dynkinValency, sumFin_eq]
      apply Finset.sum_nonneg
      intro j _
      split_ifs with h
      · exact le_refl _
      · have := C.off_nonpos j i h
        linarith
    · simp only [rootHeight, sumFin_eq, twoRhoPrimeOf, rootSub, sumSimpleRoots,
        Finset.sum_sub_distrib]
      simp
    · unfold simpleRefl
      rw [h2 i]
    · unfold simpleRefl
      rw [hval i]
    · simp only [IsHalfIntegral, hval]
  · intro n hn
    have hS : ∀ k : Fin n, sumRoots (posRootsA n) k =
        ((k.val + 1 : ℕ) : ℤ) * ((n - k.val : ℕ) : ℤ) := by
      intro k
      rw [posRootsA, aux_sum, show min n (k.val + 1) = k.val + 1 by omega]
    have hQ : ∀ k : Fin n, sumRoots ((posRootsA n).filter
        (fun v => !decide (2 ≤ rootHeight v))) k = 1 := by
      intro k
      rw [posRootsA, aux_filter_sum n k n le_rfl, if_pos k.isLt]
    have hN : ∀ k : Fin n, sumRoots (nonSimpleRootsA n) k =
        ((k.val + 1 : ℕ) : ℤ) * ((n - k.val : ℕ) : ℤ) - 1 := by
      intro k
      have := sumRoots_filter (fun v => decide (2 ≤ rootHeight v)) (posRootsA n) k
      rw [hS, hQ] at this
      unfold nonSimpleRootsA
      linarith
    have hL : 2 * (posRootsA n).length = n * (n + 1) := by
      have := aux_length n n le_rfl
      simpa [posRootsA] using this
    have hLQ : ((posRootsA n).filter (fun v => !decide (2 ≤ rootHeight v))).length = n :=
      aux_filter_length n n le_rfl
    have hSf : sumRoots (posRootsA n) = fun j => ((j.val + 1 : ℕ) : ℤ) * ((n - j.val : ℕ) : ℤ) :=
      funext hS
    have hNf : sumRoots (nonSimpleRootsA n) =
        fun j => ((j.val + 1 : ℕ) : ℤ) * ((n - j.val : ℕ) : ℤ) - 1 := funext hN
    have hpairN : ∀ i : Fin n, corootPair (CA n) (sumRoots (nonSimpleRootsA n)) i =
        if n = 1 then 0 else if i.val = 0 ∨ i.val + 1 = n then 1 else 2 := by
      intro i
      rw [hNf, CA_pair n (fun k => ((k + 1 : ℕ) : ℤ) * ((n - k : ℕ) : ℤ) - 1) i]
      have h := pairF n i.val i.isLt
      split_ifs at h ⊢ <;> omega
    refine ⟨CA n, rfl, hL, ?_, hS, hN, ?_, ?_, hpairN, ?_, ?_, ?_, ?_⟩
    · have := List.length_eq_length_filter_add (l := posRootsA n)
        (fun v => decide (2 ≤ rootHeight v))
      simp only [hLQ] at this
      unfold nonSimpleRootsA
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      nlinarith [this, hL]
    · funext k
      simp only [twoRhoPrimeOf, rootSub, sumSimpleRoots]
      rw [hN, hS]
    · intro i
      rw [hSf, CA_pair n (fun k => ((k + 1 : ℕ) : ℤ) * ((n - k : ℕ) : ℤ)) i]
      exact pairF n i.val i.isLt
    · intro h1 i
      rw [hpairN, if_pos h1]
      rfl
    · intro h2 hh
      have := hh ⟨0, by omega⟩
      rw [hpairN, if_neg (by omega), if_pos (Or.inl rfl)] at this
      omega
    · rw [rootHeight, sumFin_eq]
      simp only [hS]
      rw [Fin.sum_univ_eq_sum_range (fun k => ((k + 1 : ℕ) : ℤ) * ((n - k : ℕ) : ℤ)) n]
      exact sum_formula n
    · rw [rootHeight, sumFin_eq]
      simp only [hN, Finset.sum_sub_distrib]
      rw [Fin.sum_univ_eq_sum_range (fun k => ((k + 1 : ℕ) : ℤ) * ((n - k : ℕ) : ℤ)) n]
      have := sum_formula n
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      linear_combination this
  · refine ⟨⟨cartanB2Mat, by decide, by decide, by decide⟩, rfl, by decide, ?_, by decide,
      by decide, ?_⟩
    · funext i
      revert i
      decide
    · unfold IsHalfIntegral
      decide
  · refine ⟨⟨cartanD4Mat, by decide, by decide, by decide⟩, rfl, by decide, ?_, by decide,
      by decide, by decide, by decide, ?_⟩
    · funext i
      revert i
      decide
    · unfold IsHalfIntegral
      decide
