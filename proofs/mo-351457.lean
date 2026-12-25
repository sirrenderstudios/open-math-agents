import OMAStatements.S_mo_351457

open OMA.S_mo_351457

private def sumModAux (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => sumModAux n k + n % (k + 1)

private lemma sumModAux_eq (n m : ℕ) : sumModAux n m = ∑ k ∈ Finset.Icc 1 m, n % k := by
  induction m with
  | zero => simp [sumModAux]
  | succ k ih =>
    rw [sumModAux, ih, show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
    rw [Finset.sum_insert (by simp), add_comm]

private def sumHypAux (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | q + 1 =>
    let a := max 47 (n / (q + 2))
    let b := max 47 (n / (q + 1))
    sumHypAux n q + ((b - a) * n - (q + 1) * (b * (b + 1) / 2 - a * (a + 1) / 2))

private def SFast (n : ℕ) : ℕ :=
  sumModAux n (min n 47) + sumHypAux n 46

private lemma sum_Ioc_id (a b : ℕ) (hab : a ≤ b) :
    ∑ k ∈ Finset.Ioc a b, k = b * (b + 1) / 2 - a * (a + 1) / 2 := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha; simp
  | succ m ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · have ham : a ≤ m := by omega
      have hsplit : Finset.Ioc a (m + 1) = insert (m + 1) (Finset.Ioc a m) := by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp), ih ham]
      have h1 : (m + 1) * (m + 1 + 1) / 2 = m * (m + 1) / 2 + (m + 1) := by
        have h2 : (m + 1) * (m + 1 + 1) = m * (m + 1) + 2 * (m + 1) := by ring
        rw [h2, Nat.add_mul_div_left _ _ (by omega : 0 < 2)]
      have hle : a * (a + 1) / 2 ≤ m * (m + 1) / 2 :=
        Nat.div_le_div_right (Nat.mul_le_mul ham (by omega))
      rw [h1]
      omega

private lemma sum_Ioc_mod (n q : ℕ) (hq : 0 < q) :
    let a := max 47 (n / (q + 1))
    let b := max 47 (n / q)
    ∑ k ∈ Finset.Ioc a b, n % k =
      (b - a) * n - q * (b * (b + 1) / 2 - a * (a + 1) / 2) := by
  intro a b
  have hab : a ≤ b := max_le_max_left 47 (Nat.div_le_div_left (by omega) hq)
  have hmod : ∀ k ∈ Finset.Ioc a b, n % k = n - q * k := by
    intro k hk
    rw [Finset.mem_Ioc] at hk
    have hka : n / (q + 1) < k := lt_of_le_of_lt (le_max_right _ _) hk.1
    have hkb : k ≤ n / q := by
      have hk47 : 47 < k := lt_of_le_of_lt (le_max_left _ _) hk.1
      have : k ≤ max 47 (n / q) := hk.2
      omega
    have hq_eq : n / k = q := by
      have h1 : q * k ≤ n := by
        have := Nat.mul_le_mul_left q hkb
        exact this.trans (Nat.mul_div_le n q)
      have h2 : n < (q + 1) * k := by
        have hkpos : 0 < k := by omega
        by_contra hle
        push_neg at hle
        have : q + 1 ≤ n / k := (Nat.le_div_iff_mul_le hkpos).mpr (by linarith)
        have : n / (q + 1) ≥ k := (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
        omega
      have hkpos : 0 < k := by omega
      have hge : q ≤ n / k := (Nat.le_div_iff_mul_le hkpos).mpr (by linarith)
      have hlt : n / k < q + 1 := (Nat.div_lt_iff_lt_mul hkpos).mpr (by linarith)
      omega
    have hdiv := Nat.div_add_mod n k
    rw [hq_eq] at hdiv
    exact Nat.eq_sub_of_add_eq' (by rw [mul_comm]; exact hdiv)
  rw [Finset.sum_congr rfl hmod]
  have hle_each : ∀ k ∈ Finset.Ioc a b, q * k ≤ n := by
    intro k hk
    rw [Finset.mem_Ioc] at hk
    have hk47 : 47 < k := lt_of_le_of_lt (le_max_left _ _) hk.1
    have hkb : k ≤ n / q := by have : k ≤ max 47 (n / q) := hk.2; omega
    exact (Nat.mul_le_mul_left q hkb).trans (Nat.mul_div_le n q)
  have hsum_add : ∑ k ∈ Finset.Ioc a b, (n - q * k) + ∑ k ∈ Finset.Ioc a b, q * k =
      ∑ _k ∈ Finset.Ioc a b, n := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k hk => Nat.sub_add_cancel (hle_each k hk))
  rw [Finset.sum_const, Nat.card_Ioc, smul_eq_mul, ← Finset.mul_sum, sum_Ioc_id a b hab] at hsum_add
  omega

private lemma sumHypAux_eq (n m : ℕ) :
    sumHypAux n m = ∑ k ∈ Finset.Ioc (max 47 (n / (m + 1))) (max 47 n), n % k := by
  induction m with
  | zero => simp [sumHypAux]
  | succ q ih =>
    rw [sumHypAux, ih, ← sum_Ioc_mod n (q + 1) (by omega)]
    have hle1 : max 47 (n / (q + 2)) ≤ max 47 (n / (q + 1)) :=
      max_le_max_left 47 (Nat.div_le_div_left (by omega) (by omega))
    have hle2 : max 47 (n / (q + 1)) ≤ max 47 n :=
      max_le_max_left 47 (Nat.div_le_self n (q + 1))
    rw [add_comm, Finset.sum_Ioc_consecutive _ hle1 hle2]

private lemma SFast_eq_S (n : ℕ) (hn : n ≤ 2161) : SFast n = S n := by
  unfold SFast S
  rw [sumModAux_eq, sumHypAux_eq]
  have hdiv0 : n / 47 ≤ 47 := by omega
  have hmax1 : max 47 (n / 47) = 47 := max_eq_left hdiv0
  rw [hmax1]
  by_cases h47 : n ≤ 47
  · rw [min_eq_left h47, max_eq_left h47, Finset.Ioc_self, Finset.sum_empty, add_zero]
  · push_neg at h47
    rw [min_eq_right h47.le, max_eq_right h47.le]
    have hsplit : Finset.Icc 1 n = Finset.Icc 1 47 ∪ Finset.Ioc 47 n := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
    rw [hsplit, Finset.sum_union]
    rw [Finset.disjoint_left]
    intro x hx hy
    simp only [Finset.mem_Icc, Finset.mem_Ioc] at hx hy
    omega

private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]

private def isPrimeFast (p : ℕ) : Bool :=
  2 ≤ p && smallPrimes.all (fun d => d * d > p || p % d != 0)

private lemma isPrimeFast_eq (p : ℕ) (hp : p ≤ 2161) : isPrimeFast p = true ↔ p.Prime := by
  unfold isPrimeFast
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨hp2, hall⟩
    by_contra hnp
    have hmp := Nat.minFac_prime (by omega : p ≠ 1)
    have hsq : p.minFac * p.minFac ≤ p := by
      rw [← sq]
      exact Nat.minFac_sq_le_self (by omega) hnp
    have hle47 : p.minFac ≤ 47 := by nlinarith
    have hmem : p.minFac ∈ smallPrimes := by
      have hfin : ∀ q ≤ 47, q.Prime → q ∈ smallPrimes := by decide
      exact hfin p.minFac hle47 hmp
    rcases hall p.minFac hmem with hgt | hmod
    · omega
    · exact hmod (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd p))
  · intro hpr
    refine ⟨hpr.two_le, fun d hd => ?_⟩
    by_cases hgt : d * d > p
    · left; exact hgt
    · right
      intro hmod
      have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero hmod
      have hd2 : 2 ≤ d := by
        simp only [smallPrimes, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
      have hdlt : d < p := by nlinarith
      rcases hpr.eq_one_or_self_of_dvd d hdvd with h1 | hself <;> omega

private def checkOne (p : ℕ) : Bool :=
  (isPrimeFast p && (SFast p % p == 0)) == (p == 2 || p == 11 || p == 17 || p == 2161)

private def checkRange (lo : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 => checkOne (lo + n) && checkRange lo n

private lemma checkRange_spec (lo n p : ℕ) (h : checkRange lo n = true) (h1 : lo ≤ p) (h2 : p < lo + n) :
    checkOne p = true := by
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [checkRange, Bool.and_eq_true] at h
    rcases eq_or_lt_of_le (show p ≤ lo + k by omega) with rfl | hlt
    · exact h.1
    · exact ih h.2 hlt

private def checkBlocks : ℕ → Bool
  | 0 => true
  | b + 1 => checkRange (b * 100) 100 && checkBlocks b

private lemma checkBlocks_spec (B p : ℕ) (h : checkBlocks B = true) (hp : p < B * 100) :
    checkOne p = true := by
  induction B with
  | zero => omega
  | succ b ih =>
    simp only [checkBlocks, Bool.and_eq_true] at h
    by_cases hge : b * 100 ≤ p
    · exact checkRange_spec (b * 100) 100 p h.1 hge (by omega)
    · exact ih h.2 (by omega)

private lemma checkBlocks_22 : checkBlocks 22 = true := by decide

theorem OMA.solution : type_of% @OMA.S_mo_351457.main := by
  intro p hp
  have h1 := checkBlocks_spec 22 p checkBlocks_22 (by omega)
  unfold checkOne at h1
  simp only [beq_iff_eq] at h1
  have hiff : (isPrimeFast p = true ∧ SFast p % p = 0) ↔ (p = 2 ∨ p = 11 ∨ p = 17 ∨ p = 2161) := by
    have h1' : ((isPrimeFast p && (SFast p % p == 0)) = true) ↔ ((p == 2 || p == 11 || p == 17 || p == 2161) = true) := by
      rw [h1]
    simpa [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, or_assoc] using h1'
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rw [← hiff, isPrimeFast_eq p hp, SFast_eq_S p hp]
  constructor
  · rintro ⟨hpr, hgcd⟩
    refine ⟨hpr, ?_⟩
    have hdvd : p ∣ S p := by
      have hg := Nat.gcd_dvd_left p (S p)
      rcases hpr.eq_one_or_self_of_dvd _ hg with h1' | hself
      · omega
      · have hg2 := Nat.gcd_dvd_right p (S p); rw [hself] at hg2; exact hg2
    exact Nat.mod_eq_zero_of_dvd hdvd
  · rintro ⟨hpr, hmod⟩
    refine ⟨hpr, ?_⟩
    have hdvd : p ∣ S p := Nat.dvd_of_mod_eq_zero hmod
    have hgcd : Nat.gcd p (S p) = p := Nat.gcd_eq_left hdvd
    rw [hgcd]
    exact hpr.one_lt
