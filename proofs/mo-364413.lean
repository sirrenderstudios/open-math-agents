import OMAStatements.S_mo_364413

private def powModAux (a m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | fuel + 1, n =>
    if n = 0 then 1 % m
    else
      let half := powModAux a m fuel (n / 2)
      let sq := (half * half) % m
      if n % 2 = 0 then sq else (sq * a) % m

private lemma powModAux_eq (a m fuel n : ℕ) (hn : n < 2 ^ fuel) :
    powModAux a m fuel n = a ^ n % m := by
  induction fuel generalizing n with
  | zero =>
    have h0 : n = 0 := by omega
    subst h0
    simp [powModAux]
  | succ fuel ih =>
    simp only [powModAux]
    split_ifs with h0 hev
    · subst h0; simp
    · have hlt : n / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      rw [ih (n / 2) hlt]
      have hsq : (a ^ (n / 2) % m * (a ^ (n / 2) % m)) % m = a ^ (2 * (n / 2)) % m := by
        rw [Nat.mul_mod_mod, Nat.mod_mul_mod, ← pow_add, two_mul]
      rw [hsq, show 2 * (n / 2) = n by omega]
    · have hlt : n / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      rw [ih (n / 2) hlt]
      have hsq : (a ^ (n / 2) % m * (a ^ (n / 2) % m)) % m = a ^ (2 * (n / 2)) % m := by
        rw [Nat.mul_mod_mod, Nat.mod_mul_mod, ← pow_add, two_mul]
      rw [hsq, Nat.mod_mul_mod, ← pow_succ, show 2 * (n / 2) + 1 = n by omega]

private lemma isLeast_order_of_primes (r M k : ℕ) (ps : List ℕ) (hM : 1 < M) (hk : 0 < k) (hklt : k < 2 ^ 14)
    (h1 : powModAux r M 14 k = 1)
    (hps : ∀ p, p.Prime → p ∣ k → p ∈ ps)
    (hpr : ∀ p ∈ ps, powModAux r M 14 (k / p) ≠ 1) :
    IsLeast {j : ℕ | 0 < j ∧ r ^ j ≡ 1 [MOD M]} k := by
  haveI : NeZero M := ⟨by omega⟩
  have hmod1 : 1 % M = 1 := Nat.mod_eq_of_lt hM
  have hpow1 : (r : ZMod M) ^ k = 1 := by
    rw [← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff]
    rw [Nat.ModEq, hmod1, ← powModAux_eq r M 14 k hklt]
    exact h1
  have hord : orderOf (r : ZMod M) = k := by
    apply orderOf_eq_of_pow_and_pow_div_prime hk hpow1
    intro p hp hpk
    have hne := hpr p (hps p hp hpk)
    have hdivlt : k / p < 2 ^ 14 := lt_of_le_of_lt (Nat.div_le_self k p) hklt
    intro heq
    rw [← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff, Nat.ModEq, hmod1, ← powModAux_eq r M 14 (k / p) hdivlt] at heq
    exact hne heq
  constructor
  · refine ⟨hk, ?_⟩
    rw [Nat.ModEq, hmod1, ← powModAux_eq r M 14 k hklt]
    exact h1
  · intro j ⟨hjpos, hjmod⟩
    have hjpow : (r : ZMod M) ^ j = 1 := by
      rw [← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff]
      exact hjmod
    have hdvd : orderOf (r : ZMod M) ∣ j := orderOf_dvd_of_pow_eq_one hjpow
    rw [hord] at hdvd
    exact Nat.le_of_dvd hjpos hdvd

private lemma dvd_prime_list {p : ℕ} (hp : p.Prime) :
    ∀ l : List ℕ, (∀ q ∈ l, q.Prime) → p ∣ l.prod → p ∈ l
  | [], _, h => absurd (Nat.le_of_dvd (by simp) h) (not_le_of_gt hp.one_lt)
  | q :: l, hq, h => by
    rw [List.prod_cons] at h
    rcases hp.dvd_mul.mp h with h1 | h2
    · have hqp : q.Prime := hq q (List.mem_cons_self ..)
      have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp hqp).mp h1
      rw [heq]; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem q (dvd_prime_list hp l (fun r hr => hq r (List.mem_cons_of_mem q hr)) h2)

private lemma primorial_2 : primorial 2 = 2 := by unfold primorial; decide
private lemma primorial_3 : primorial 3 = 6 := by unfold primorial; decide
private lemma primorial_5 : primorial 5 = 30 := by unfold primorial; decide
private lemma primorial_7 : primorial 7 = 210 := by unfold primorial; decide
private lemma primorial_11 : primorial 11 = 2310 := by unfold primorial; decide
private lemma primorial_13 : primorial 13 = 30030 := by unfold primorial; decide
private lemma primorial_17 : primorial 17 = 510510 := by unfold primorial; decide
private lemma primorial_19 : primorial 19 = 9699690 := by unfold primorial; decide
private lemma primorial_23 : primorial 23 = 223092870 := by unfold primorial; decide

private lemma check_case (q r M k : ℕ) (ps : List ℕ) (hM : primorial q = M) (hM1 : 1 < M) (hk : 0 < k) (hklt : k < 2 ^ 14)
    (hq : q.Prime) (hr : r.Prime)
    (hgap : ∀ p ∈ Finset.Ioo q r, ¬ p.Prime)
    (h1 : powModAux r M 14 k = 1)
    (hprod : ps.prod = k) (hpsp : ∀ p ∈ ps, p.Prime)
    (hpr : ∀ p ∈ ps, powModAux r M 14 (k / p) ≠ 1) :
    q.Prime ∧ r.Prime ∧ (∀ p, q < p → p < r → ¬ p.Prime) ∧
      IsLeast {j : ℕ | 0 < j ∧ r ^ j ≡ 1 [MOD primorial q]} k := by
  refine ⟨hq, hr, fun p h1' h2' => hgap p (Finset.mem_Ioo.mpr ⟨h1', h2'⟩), ?_⟩
  rw [hM]
  exact isLeast_order_of_primes r M k ps hM1 hk hklt h1
    (fun p hp hpk => dvd_prime_list hp ps hpsp (hprod.symm ▸ hpk)) hpr

theorem OMA.solution : type_of% @OMA.S_mo_364413.main := by
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact check_case 2 3 2 1 [] primorial_2 (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide) rfl (by decide) (by decide)
  · exact check_case 3 5 6 2 [2] primorial_3 (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide) rfl (by decide) (by decide)
  · exact check_case 5 7 30 4 [2, 2] primorial_5 (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide) rfl (by decide) (by decide)
  · exact check_case 7 11 210 6 [2, 3] primorial_7 (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide) rfl (by decide) (by decide)
  · exact check_case 11 13 2310 20 [2, 2, 5] primorial_11 (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide) rfl (by decide) (by decide)
  · exact check_case 13 17 30030 60 [2, 2, 3, 5] primorial_13 (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide) rfl (by decide) (by decide)
  · exact check_case 17 19 510510 120 [2, 2, 2, 3, 5] primorial_17 (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide) rfl (by decide) (by decide)
  · exact check_case 19 23 9699690 144 [2, 2, 2, 2, 3, 3] primorial_19 (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide) rfl (by decide) (by decide)
  · exact check_case 23 29 223092870 7920 [2, 2, 2, 2, 3, 3, 5, 11] primorial_23 (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide) rfl (by decide) (by decide)
