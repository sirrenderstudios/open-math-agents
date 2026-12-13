-- Upstream: statements/mo-437300.lean (declaration OMA.S_mo_437300.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_437300
import Mathlib

open OMA.S_mo_437300

theorem OMA.aux1 : ∀ {m : ℕ} (f : Fin m → ℤ), finIntSum f = ∑ i, f i := by
  intro m
  induction m with
  | zero => intro f; simp [finIntSum]
  | succ m ih =>
    intro f
    rw [Fin.sum_univ_castSucc, ← ih]
    rfl

theorem OMA.aux2 (n : ℕ) (m : Fin (n + 1) → ℤ) (j : Fin (n + 1)) :
    divAn n m (singletonSubset n j) = m j := by
  unfold divAn singletonSubset
  rw [OMA.aux1]
  simp

theorem OMA.aux3 (k : ℕ) : finIntSum (fun _ : Fin k => (0 : ℤ)) = 0 := by
  rw [OMA.aux1]; simp

theorem OMA.aux4 (a b : Fin 6 → ℤ) :
    interA2 a b = a 0 * (b 5 + b 1 - b 0) + a 1 * (b 0 + b 2 - b 1) + a 2 * (b 1 + b 3 - b 2) +
      a 3 * (b 2 + b 4 - b 3) + a 4 * (b 3 + b 5 - b 4) + a 5 * (b 4 + b 0 - b 5) := by
  have hn : next6 0 = 1 ∧ next6 1 = 2 ∧ next6 2 = 3 ∧ next6 3 = 4 ∧ next6 4 = 5 ∧ next6 5 = 0 := by
    decide
  have hp : prev6 0 = 5 ∧ prev6 1 = 0 ∧ prev6 2 = 1 ∧ prev6 3 = 2 ∧ prev6 4 = 3 ∧ prev6 5 = 4 := by
    decide
  obtain ⟨n0, n1, n2, n3, n4, n5⟩ := hn
  obtain ⟨p0, p1, p2, p3, p4, p5⟩ := hp
  unfold interA2
  rw [OMA.aux1, Fin.sum_univ_six]
  simp only [n0, n1, n2, n3, n4, n5, p0, p1, p2, p3, p4, p5]

theorem OMA.aux5 (m1 m2 : ℤ) :
    divA2 (m1, m2) 0 = m1 ∧ divA2 (m1, m2) 1 = m1 + m2 ∧ divA2 (m1, m2) 2 = m2 ∧
    divA2 (m1, m2) 3 = -m1 ∧ divA2 (m1, m2) 4 = -m1 - m2 ∧ divA2 (m1, m2) 5 = -m2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · show m1 * 1 + m2 * 0 = m1; ring
  · show m1 * 1 + m2 * 1 = m1 + m2; ring
  · show m1 * 0 + m2 * 1 = m2; ring
  · show m1 * (-1) + m2 * 0 = -m1; ring
  · show m1 * (-1) + m2 * (-1) = -m1 - m2; ring
  · show m1 * 0 + m2 * (-1) = -m2; ring

theorem OMA.aux6 (a : Fin 6 → ℤ) :
    chiA2 a = 1 + (a 0 * a 1 + a 1 * a 2 + a 2 * a 3 + a 3 * a 4 + a 4 * a 5 + a 5 * a 0) -
      (a 0 * (a 0 - 1) / 2 + a 1 * (a 1 - 1) / 2 + a 2 * (a 2 - 1) / 2 + a 3 * (a 3 - 1) / 2 +
        a 4 * (a 4 - 1) / 2 + a 5 * (a 5 - 1) / 2) := by
  have hn : next6 0 = 1 ∧ next6 1 = 2 ∧ next6 2 = 3 ∧ next6 3 = 4 ∧ next6 4 = 5 ∧ next6 5 = 0 := by
    decide
  obtain ⟨n0, n1, n2, n3, n4, n5⟩ := hn
  unfold chiA2
  rw [OMA.aux1, OMA.aux1, Fin.sum_univ_six, Fin.sum_univ_six]
  simp only [n0, n1, n2, n3, n4, n5]

theorem OMA.aux7 (x : ℤ) : 2 * (x * (x - 1) / 2) = x * (x - 1) :=
  Int.two_mul_ediv_two_of_even (Int.even_mul_pred_self x)

theorem OMA.aux8 : ∀ (w : ℕ) (F G : ℕ → ℤ), (∀ t, t < w → F t = G t) →
    natIntSum w F = natIntSum w G := by
  intro w
  induction w with
  | zero => intro F G _; rfl
  | succ w ih =>
    intro F G h
    show natIntSum w F + F w = natIntSum w G + G w
    rw [ih F G (fun t ht => h t (Nat.lt_succ_of_lt ht)), h w (Nat.lt_succ_self w)]

theorem OMA.aux11 (k : ℤ) :
    max 0 k * (max 0 k + 1) - max 0 (k - 1) * (max 0 (k - 1) + 1) = 2 * max 0 k := by
  rcases le_or_gt k 0 with h | h
  · rw [max_eq_left h, max_eq_left (by omega)]; ring
  · rw [max_eq_right (by omega), max_eq_right (by omega)]; ring

theorem OMA.aux10 (A r p C : ℤ) : ∀ w : ℕ,
    2 * natIntSum w (fun t => C - max 0 (A + (t : ℤ) - r) - max 0 (p - A - (t : ℤ))) =
      2 * (w : ℤ) * C -
        (max 0 (A + (w : ℤ) - 1 - r) * (max 0 (A + (w : ℤ) - 1 - r) + 1) -
          max 0 (A - 1 - r) * (max 0 (A - 1 - r) + 1)) +
        (max 0 (p - A - (w : ℤ)) * (max 0 (p - A - (w : ℤ)) + 1) -
          max 0 (p - A) * (max 0 (p - A) + 1)) := by
  intro w
  induction w with
  | zero => simp [natIntSum]
  | succ w ih =>
    have h1 : A + ((w + 1 : ℕ) : ℤ) - 1 - r = A + (w : ℤ) - r := by push_cast; ring
    have h2 : A + (w : ℤ) - 1 - r = A + (w : ℤ) - r - 1 := by ring
    have h3 : p - A - ((w + 1 : ℕ) : ℤ) = p - A - (w : ℤ) - 1 := by push_cast; ring
    have e1 := OMA.aux11 (A + (w : ℤ) - r)
    have e2 := OMA.aux11 (p - A - (w : ℤ))
    rw [h2] at ih
    show 2 * (natIntSum w (fun t => C - max 0 (A + (t : ℤ) - r) - max 0 (p - A - (t : ℤ))) +
      (C - max 0 (A + (w : ℤ) - r) - max 0 (p - A - (w : ℤ)))) = _
    rw [h1, h3, Nat.cast_succ]
    linear_combination ih + e1 + e2

theorem OMA.solution : type_of% @OMA.S_mo_437300.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro m hm S
      unfold picProjAn
      simp only [OMA.aux2]
      have h1 : divAn n m S = finIntSum (fun i : Fin n =>
          if S ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ then m ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ else 0) +
          (if S ⟨n, Nat.lt_succ_self n⟩ then m ⟨n, Nat.lt_succ_self n⟩ else 0) := rfl
      have h2 : finIntSum (fun i : Fin n => m ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
          m ⟨n, Nat.lt_succ_self n⟩ = 0 := hm
      rw [h1]
      split_ifs <;> omega
    · intro a ha
      obtain ⟨M, hM⟩ : ∃ M : Fin (n + 1) → ℤ, M = fun j => if j.val < n then
          a (singletonSubset n j) else
          -finIntSum (fun i : Fin n => a (singletonSubset n ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) :=
        ⟨_, rfl⟩
      have hMc : ∀ i : Fin n, M ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ =
          a (singletonSubset n ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) := by
        intro i; rw [hM]; exact if_pos i.isLt
      have hMl : M ⟨n, Nat.lt_succ_self n⟩ =
          -finIntSum (fun i : Fin n => a (singletonSubset n ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) := by
        rw [hM]; exact if_neg (lt_irrefl n)
      refine ⟨M, ?_, ?_⟩
      · show finIntSum (fun i : Fin n => M ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
          M ⟨n, Nat.lt_succ_self n⟩ = 0
        simp only [hMc, hMl]
        exact add_neg_cancel _
      · intro S hS
        by_cases hd : IsDroppedSingleton n S
        · obtain ⟨i, rfl⟩ := hd
          rw [OMA.aux2, hMc]
        · have h := ha S ⟨hS, hd⟩
          unfold picProjAn at h
          have h1 : divAn n M S = finIntSum (fun i : Fin n =>
              if S ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ then M ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
              else 0) +
              (if S ⟨n, Nat.lt_succ_self n⟩ then M ⟨n, Nat.lt_succ_self n⟩ else 0) := rfl
          rw [h1]
          simp only [hMc, hMl]
          split_ifs at h ⊢ <;> omega
    · intro b S hS
      unfold picProjAn
      have h0 : ∀ i : Fin n,
          picSectAn n b (singletonSubset n ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = 0 := fun i =>
        if_pos ⟨i, fun j => by simp [singletonSubset, Fin.ext_iff]⟩
      have h1 : picSectAn n b S = b S := if_neg (fun ⟨i, hi⟩ =>
        hS.2 ⟨i, funext fun j => by rw [hi j]; simp [singletonSubset, Fin.ext_iff]⟩)
      simp [h0, h1, OMA.aux3]
    · unfold picRankCount
      have hN : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ]; ring
      have h2n : 2 ≤ 2 ^ n := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
      have hlt : ∀ i, i < n → 2 ^ i < 2 ^ n := fun i hi =>
        Nat.pow_lt_pow_right (by norm_num) hi
      obtain ⟨N, hNdef⟩ : ∃ N, N = 2 ^ (n + 1) := ⟨_, rfl⟩
      rw [← hNdef]
      rw [hNdef.symm] at hN
      rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
      have hset : ((List.range N).filter (fun mask =>
          decide (mask ≠ 0 ∧ mask ≠ N - 1 ∧ ∀ i : Fin n, mask ≠ 2 ^ i.val))).toFinset =
          Finset.range N \ insert 0 (insert (N - 1) ((Finset.range n).image (fun i => 2 ^ i))) := by
        ext x
        simp only [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq,
          Finset.mem_sdiff, Finset.mem_insert, Finset.mem_image, Finset.mem_range]
        constructor
        · rintro ⟨hx, h0, h1, h2⟩
          refine ⟨hx, ?_⟩
          rintro (h | h | ⟨i, hi, h⟩)
          · exact h0 h
          · exact h1 h
          · exact h2 ⟨i, hi⟩ h.symm
        · rintro ⟨hx, hE⟩
          exact ⟨hx, fun h => hE (Or.inl h), fun h => hE (Or.inr (Or.inl h)),
            fun i h => hE (Or.inr (Or.inr ⟨i.val, i.isLt, h.symm⟩))⟩
      rw [hset, Finset.card_sdiff_of_subset, Finset.card_range]
      · have hc : (insert 0 (insert (N - 1) ((Finset.range n).image (fun i => 2 ^ i)))).card
            = n + 2 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_image_of_injective _ (Nat.pow_right_injective (le_refl 2)),
            Finset.card_range]
          · simp only [Finset.mem_image, Finset.mem_range, not_exists, not_and]
            intro i hi h
            have := hlt i hi
            omega
          · simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_range, not_or, not_exists,
              not_and]
            refine ⟨by omega, fun i _ h => ?_⟩
            have : 0 < 2 ^ i := Nat.pos_of_ne_zero (by positivity)
            omega
        rw [hc]; omega
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_range] at hx ⊢
        rcases hx with h | h | ⟨i, hi, h⟩
        · omega
        · omega
        · have := hlt i hi
          omega
    · intro mask hmask
      have hbit : ∀ j : Fin (n + 1), bitSubset (n + 1) mask j = mask.testBit j.val := fun j => by
        unfold bitSubset; rw [Nat.testBit_eq_decide_div_mod_eq]
      have hhigh : ∀ i, n + 1 ≤ i → mask.testBit i = false := fun i hi =>
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hmask (Nat.pow_le_pow_right (by norm_num) hi))
      have hA : (∃ i : Fin (n + 1), bitSubset (n + 1) mask i = true) ↔ mask ≠ 0 := by
        constructor
        · rintro ⟨i, hi⟩ h0
          rw [hbit, h0, Nat.zero_testBit] at hi
          exact Bool.false_ne_true hi
        · intro h0
          by_contra hne
          simp only [not_exists] at hne
          apply h0
          apply Nat.eq_of_testBit_eq
          intro i
          rw [Nat.zero_testBit]
          by_cases hi : i < n + 1
          · have h := hne ⟨i, hi⟩
            rw [hbit] at h
            simpa using h
          · exact hhigh i (by omega)
      have hB : (∃ j : Fin (n + 1), bitSubset (n + 1) mask j = false) ↔
          mask ≠ 2 ^ (n + 1) - 1 := by
        constructor
        · rintro ⟨j, hj⟩ h1
          rw [hbit, h1, Nat.testBit_two_pow_sub_one] at hj
          have := j.isLt
          simp at hj
          omega
        · intro h1
          by_contra hne
          simp only [not_exists] at hne
          apply h1
          apply Nat.eq_of_testBit_eq
          intro i
          rw [Nat.testBit_two_pow_sub_one]
          by_cases hi : i < n + 1
          · have h := hne ⟨i, hi⟩
            rw [hbit] at h
            simp only [Bool.not_eq_false] at h
            rw [h]; simp [hi]
          · rw [hhigh i (by omega)]; simp [hi]
      have hC : IsDroppedSingleton n (bitSubset (n + 1) mask) ↔ ∃ i : Fin n, mask = 2 ^ i.val := by
        constructor
        · rintro ⟨i, hi⟩
          refine ⟨i, Nat.eq_of_testBit_eq fun k => ?_⟩
          rw [Nat.testBit_two_pow]
          have hil := i.isLt
          by_cases hk : k < n + 1
          · have h := congrFun hi ⟨k, hk⟩
            rw [hbit] at h
            rw [show mask.testBit k = singletonSubset n ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨k, hk⟩
              from h]
            by_cases hik : k = i.val
            · subst hik; simp [singletonSubset]
            · have hik' : ¬ i.val = k := fun h => hik h.symm
              simp [singletonSubset, Fin.ext_iff, hik, hik']
          · rw [hhigh k (by omega)]
            have hik' : ¬ i.val = k := by omega
            simp [hik']
        · rintro ⟨i, hi⟩
          refine ⟨i, funext fun j => ?_⟩
          rw [hbit, hi, Nat.testBit_two_pow]
          by_cases hik : j.val = i.val
          · simp [singletonSubset, Fin.ext_iff, hik]
          · have hik' : ¬ i.val = j.val := fun h => hik h.symm
            simp [singletonSubset, Fin.ext_iff, hik, hik']
      unfold IsPicBasisRay IsRay
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨hA.1 h1, hB.1 h2, fun i h => h3 (hC.2 ⟨i, h⟩)⟩
      · rintro ⟨h0, h1, h2⟩
        refine ⟨⟨hA.2 h0, hB.2 h1⟩, fun hd => ?_⟩
        obtain ⟨i, h⟩ := hC.1 hd
        exact h2 i h
  · refine ⟨by decide, by decide, by decide, ?_, by decide, by decide, by decide,
      ⟨(-2, 1), by decide⟩, by decide⟩
    rintro ⟨m1, m2⟩ b
    obtain ⟨d0, d1, d2, d3, d4, d5⟩ := OMA.aux5 m1 m2
    rw [OMA.aux4, OMA.aux4]
    simp only [d0, d1, d2, d3, d4, d5]
    constructor <;> ring
  · refine ⟨?_, ?_, ?_, ?_, by decide, by decide⟩
    · intro a
      rw [OMA.aux6, OMA.aux4]
      simp only [divAdd, antiCanonA2]
      have e0 := OMA.aux7 (a 0)
      have e1 := OMA.aux7 (a 1)
      have e2 := OMA.aux7 (a 2)
      have e3 := OMA.aux7 (a 3)
      have e4 := OMA.aux7 (a 4)
      have e5 := OMA.aux7 (a 5)
      linear_combination -e0 - e1 - e2 - e3 - e4 - e5
    · rintro a ⟨m1, m2⟩
      obtain ⟨d0, d1, d2, d3, d4, d5⟩ := OMA.aux5 m1 m2
      have c0 : divAdd a (divA2 (m1, m2)) 0 = a 0 + m1 := by show a 0 + _ = _; rw [d0]
      have c1 : divAdd a (divA2 (m1, m2)) 1 = a 1 + (m1 + m2) := by show a 1 + _ = _; rw [d1]
      have c2 : divAdd a (divA2 (m1, m2)) 2 = a 2 + m2 := by show a 2 + _ = _; rw [d2]
      have c3 : divAdd a (divA2 (m1, m2)) 3 = a 3 + -m1 := by show a 3 + _ = _; rw [d3]
      have c4 : divAdd a (divA2 (m1, m2)) 4 = a 4 + (-m1 - m2) := by show a 4 + _ = _; rw [d4]
      have c5 : divAdd a (divA2 (m1, m2)) 5 = a 5 + -m2 := by show a 5 + _ = _; rw [d5]
      rw [OMA.aux6, OMA.aux6]
      simp only [c0, c1, c2, c3, c4, c5]
      have e0 := OMA.aux7 (a 0)
      have e1 := OMA.aux7 (a 1)
      have e2 := OMA.aux7 (a 2)
      have e3 := OMA.aux7 (a 3)
      have e4 := OMA.aux7 (a 4)
      have e5 := OMA.aux7 (a 5)
      have f0 := OMA.aux7 (a 0 + m1)
      have f1 := OMA.aux7 (a 1 + (m1 + m2))
      have f2 := OMA.aux7 (a 2 + m2)
      have f3 := OMA.aux7 (a 3 + -m1)
      have f4 := OMA.aux7 (a 4 + (-m1 - m2))
      have f5 := OMA.aux7 (a 5 + -m2)
      apply mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by norm_num)
      linear_combination e0 + e1 + e2 + e3 + e4 + e5 - f0 - f1 - f2 - f3 - f4 - f5
    · intro a
      have c : ∀ j : Fin 6, divSub canonA2 a j = -1 - a j := fun j => rfl
      rw [OMA.aux6, OMA.aux6]
      simp only [c]
      have e0 := OMA.aux7 (a 0)
      have e1 := OMA.aux7 (a 1)
      have e2 := OMA.aux7 (a 2)
      have e3 := OMA.aux7 (a 3)
      have e4 := OMA.aux7 (a 4)
      have e5 := OMA.aux7 (a 5)
      have f0 := OMA.aux7 (-1 - a 0)
      have f1 := OMA.aux7 (-1 - a 1)
      have f2 := OMA.aux7 (-1 - a 2)
      have f3 := OMA.aux7 (-1 - a 3)
      have f4 := OMA.aux7 (-1 - a 4)
      have f5 := OMA.aux7 (-1 - a 5)
      apply mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by norm_num)
      linear_combination e0 + e1 + e2 + e3 + e4 + e5 - f0 - f1 - f2 - f3 - f4 - f5
    · intro a hnef
      have hn : next6 0 = 1 ∧ next6 1 = 2 ∧ next6 2 = 3 ∧ next6 3 = 4 ∧ next6 4 = 5 ∧
          next6 5 = 0 := by decide
      have hp : prev6 0 = 5 ∧ prev6 1 = 0 ∧ prev6 2 = 1 ∧ prev6 3 = 2 ∧ prev6 4 = 3 ∧
          prev6 5 = 4 := by decide
      obtain ⟨n0, n1, n2, n3, n4, n5⟩ := hn
      obtain ⟨p0, p1, p2, p3, p4, p5⟩ := hp
      have g0 := hnef 0
      have g1 := hnef 1
      have g2 := hnef 2
      have g3 := hnef 3
      have g4 := hnef 4
      have g5 := hnef 5
      rw [n0, p0] at g0
      rw [n1, p1] at g1
      rw [n2, p2] at g2
      rw [n3, p3] at g3
      rw [n4, p4] at g4
      rw [n5, p5] at g5
      show natIntSum (a 3 - (-a 0) + 1).toNat (fun t =>
        if max (-a 2) (-a 1 - (-a 0 + (t : ℤ))) ≤ min (a 5) (a 4 - (-a 0 + (t : ℤ))) then
          min (a 5) (a 4 - (-a 0 + (t : ℤ))) - max (-a 2) (-a 1 - (-a 0 + (t : ℤ))) + 1
        else 0) = chiA2 a
      obtain ⟨w, hwdef⟩ : ∃ w : ℕ, w = (a 3 - (-a 0) + 1).toNat := ⟨_, rfl⟩
      rw [← hwdef]
      have hw' : (w : ℤ) = a 0 + a 3 + 1 := by
        rw [hwdef, Int.toNat_of_nonneg (by omega)]; ring
      have step1 : natIntSum w (fun t =>
          if max (-a 2) (-a 1 - (-a 0 + (t : ℤ))) ≤ min (a 5) (a 4 - (-a 0 + (t : ℤ))) then
            min (a 5) (a 4 - (-a 0 + (t : ℤ))) - max (-a 2) (-a 1 - (-a 0 + (t : ℤ))) + 1
          else 0) =
          natIntSum w (fun t => (a 5 + a 2 + 1) - max 0 (-a 0 + (t : ℤ) - (a 4 - a 5)) -
            max 0 ((a 2 - a 1) - (-a 0) - (t : ℤ))) := by
        apply OMA.aux8
        intro t ht
        have ht' : (t : ℤ) < a 0 + a 3 + 1 := by rw [← hw']; exact_mod_cast ht
        have ht0 : (0 : ℤ) ≤ (t : ℤ) := Int.natCast_nonneg t
        generalize (t : ℤ) = x at ht' ht0 ⊢
        simp only [max_def, min_def]
        split_ifs <;> omega
      rw [step1]
      have key := OMA.aux10 (-a 0) (a 4 - a 5) (a 2 - a 1) (a 5 + a 2 + 1) w
      rw [hw'] at key
      have m1 : max 0 (-a 0 + (a 0 + a 3 + 1) - 1 - (a 4 - a 5)) = a 3 - a 4 + a 5 := by
        rw [max_eq_right (by omega)]; ring
      have m2 : max 0 (-a 0 - 1 - (a 4 - a 5)) = 0 := max_eq_left (by omega)
      have m3 : max 0 (a 2 - a 1 - -a 0 - (a 0 + a 3 + 1)) = 0 := max_eq_left (by omega)
      have m4 : max 0 (a 2 - a 1 - -a 0) = a 2 - a 1 + a 0 := by
        rw [max_eq_right (by omega)]; ring
      rw [m1, m2, m3, m4] at key
      rw [OMA.aux6]
      have e0 := OMA.aux7 (a 0)
      have e1 := OMA.aux7 (a 1)
      have e2 := OMA.aux7 (a 2)
      have e3 := OMA.aux7 (a 3)
      have e4 := OMA.aux7 (a 4)
      have e5 := OMA.aux7 (a 5)
      apply mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by norm_num)
      linear_combination key + e0 + e1 + e2 + e3 + e4 + e5
