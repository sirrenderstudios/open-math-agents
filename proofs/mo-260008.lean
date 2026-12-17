-- Upstream: statements/mo-260008.lean (declaration OMA.S_mo_260008.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_260008
import Mathlib

open OMA.S_mo_260008

namespace OMA.P_mo_260008

theorem hasCard_supp : ∀ L : Nat, HasCard (fun α => ∀ i, L ≤ i → α i = false) (2 ^ L)
  | 0 => by
    refine ⟨fun _ => 0, fun _ _ => false, ?_, ?_⟩
    · intro α hα
      refine ⟨by norm_num, ?_⟩
      funext i; exact (hα i (Nat.zero_le i)).symm
    · intro m hm
      refine ⟨fun _ _ => rfl, ?_⟩
      dsimp only; simp at hm; omega
  | L + 1 => by
    obtain ⟨enc, dec, h1, h2⟩ := hasCard_supp L
    refine ⟨fun α => (if α 0 then 1 else 0) + 2 * enc (fun i => α (i + 1)),
      fun m i => if i = 0 then decide (m % 2 = 1) else dec (m / 2) (i - 1), ?_, ?_⟩
    · intro α hα
      have ht : ∀ i, L ≤ i → α (i + 1) = false := fun i hi => hα (i + 1) (by omega)
      obtain ⟨hlt, hdec⟩ := h1 _ ht
      refine ⟨?_, ?_⟩
      · dsimp only; rw [pow_succ]; split_ifs <;> omega
      · funext i
        dsimp only
        rcases i with _ | i
        · simp only [if_true]
          by_cases h : α 0 = true
          · simp only [h, if_true, decide_eq_true_eq]; omega
          · simp only [Bool.not_eq_true] at h
            simp only [h, decide_eq_false_iff_not]
            simp only [Bool.false_eq_true, if_false]; omega
        · simp only [Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel]
          have : (((if α 0 = true then 1 else 0) + 2 * enc fun i => α (i + 1)) / 2) =
              enc fun i => α (i + 1) := by split_ifs <;> omega
          rw [this, hdec]
    · intro m hm
      have hm2 : m / 2 < 2 ^ L := by rw [pow_succ] at hm; omega
      obtain ⟨hP, he⟩ := h2 _ hm2
      refine ⟨?_, ?_⟩
      · intro i hi
        dsimp only
        rw [if_neg (by omega)]
        exact hP (i - 1) (by omega)
      · have : (fun i => (if i + 1 = 0 then decide (m % 2 = 1) else dec (m / 2) (i + 1 - 1))) =
            dec (m / 2) := by
          funext i; simp
        dsimp only
        simp only [if_true]
        rw [this, he]
        rcases Nat.mod_two_eq_zero_or_one m with h | h <;> simp [h] <;> omega

theorem hasCard_transfer {P P' : (Nat → Bool) → Prop} {N : Nat}
    (f g : (Nat → Bool) → (Nat → Bool)) (hf : ∀ α, P α → P' (f α)) (hg : ∀ β, P' β → P (g β))
    (hgf : ∀ α, P α → g (f α) = α) (hfg : ∀ β, P' β → f (g β) = β) (h : HasCard P' N) :
    HasCard P N := by
  obtain ⟨enc, dec, h1, h2⟩ := h
  refine ⟨fun α => enc (f α), fun m => g (dec m), ?_, ?_⟩
  · intro α hα
    obtain ⟨a, b⟩ := h1 _ (hf α hα)
    exact ⟨a, by dsimp only; rw [b, hgf α hα]⟩
  · intro m hm
    obtain ⟨a, b⟩ := h2 m hm
    exact ⟨hg _ a, by dsimp only; rw [hfg _ a, b]⟩

theorem xorList_congr : ∀ (k : Nat) (f g : Nat → Bool), (∀ j, j < k → f j = g j) →
    xorList k f = xorList k g
  | 0, _, _, _ => rfl
  | k + 1, f, g, h => by
    simp only [xorList]
    rw [xorList_congr k f g (fun j hj => h j (by omega)), h k (by omega)]

theorem xorList_false : ∀ (k : Nat), xorList k (fun _ => false) = false
  | 0 => rfl
  | k + 1 => by simp [xorList, xorList_false k]

theorem xorList_single : ∀ (k : Nat) (f : Nat → Bool), (∀ j, 1 ≤ j → f j = false) →
    xorList (k + 1) f = f 0
  | 0, f, _ => by simp [xorList]
  | k + 1, f, h => by
    rw [xorList, xorList_single k f h, h (k + 1) (by omega)]
    simp

theorem h1_card (n k : Nat) : HasCard (IsH1Class n (k + 1)) (2 ^ (n + k)) := by
  apply hasCard_transfer (P' := fun α => ∀ i, n + k ≤ i → α i = false)
    (fun α i => if i < n + k then α i else false)
    (fun β => Function.update β (n + k) (xorList k (fun j => β (n + j))))
  · intro α _ i hi
    dsimp only
    rw [if_neg (by omega)]
  · intro β hβ
    refine ⟨?_, ?_⟩
    · intro i hi
      rw [Function.update_of_ne (by omega)]
      exact hβ i (by omega)
    · unfold coboundary1
      rw [xorList]
      have e : xorList k (fun j => Function.update β (n + k)
          (xorList k (fun j => β (n + j))) (n + j)) = xorList k (fun j => β (n + j)) := by
        apply xorList_congr
        intro j hj
        rw [Function.update_of_ne (by omega)]
      simp only [Function.update_self, e, Bool.xor_self]
  · intro α hα
    obtain ⟨hsupp, hcob⟩ := hα
    unfold coboundary1 at hcob
    rw [xorList] at hcob
    funext i
    by_cases hi : i = n + k
    · subst hi
      rw [Function.update_self]
      have e : xorList k (fun j => (fun i => if i < n + k then α i else false) (n + j)) =
          xorList k (fun j => α (n + j)) := by
        apply xorList_congr
        intro j hj
        simp only
        rw [if_pos (by omega)]
      rw [e]
      have : xorList k (fun j => α (n + j)) = α (n + k) := by
        revert hcob
        cases xorList k (fun j => α (n + j)) <;> cases α (n + k) <;> simp
      exact this
    · rw [Function.update_of_ne hi]
      split_ifs with h
      · rfl
      · exact (hsupp i (by omega)).symm
  · intro β hβ
    funext i
    split_ifs with h
    · rw [Function.update_of_ne (by omega)]
    · exact (hβ i (by omega)).symm
  · exact hasCard_supp (n + k)

end OMA.P_mo_260008

open OMA.P_mo_260008 in
theorem OMA.solution : type_of% @OMA.S_mo_260008.main := by
  intro n
  have cob0 : ∀ α, coboundary1 n 0 α = false := fun α => rfl
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rintro ⟨α, _, h⟩
    rw [cob0] at h; exact Bool.false_ne_true h
  · have e : (2 - eulerChar n 0).toNat = n := by unfold eulerChar; omega
    rw [e]
    apply hasCard_transfer (P' := fun α => ∀ i, n ≤ i → α i = false) id id
    · intro α h i hi; exact h.1 i (by omega)
    · intro β h; exact ⟨fun i hi => h i (by omega), cob0 β⟩
    · intro α _; rfl
    · intro β _; rfl
    · exact hasCard_supp n
  · intro k hk
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have e1 : (1 - eulerChar n (k + 1)).toNat = n + k := by unfold eulerChar; omega
    have e2 : (2 - eulerChar n (k + 1)).toNat = n + k + 1 := by unfold eulerChar; omega
    have e3 : (1 - eulerChar n (k + 1 + 1)).toNat = n + k + 1 := by unfold eulerChar; omega
    rw [e1, e2, e3]
    refine ⟨?_, h1_card n k, by rw [pow_succ]; ring, ?_, ?_, ?_, by rw [pow_succ]; ring⟩
    · refine ⟨fun i => decide (i = n), ?_, ?_⟩
      · intro i hi; simp; omega
      · unfold coboundary1
        rw [xorList_single k]
        · simp
        · intro j hj; simp; omega
    · intro h
      have := Nat.pow_lt_pow_right (a := 2) (by norm_num) (Nat.lt_succ_self (n + k))
      omega
    · intro α hα
      refine ⟨?_, ?_⟩
      · intro i hi; unfold restrictClass; rw [if_neg (by omega)]
      · unfold coboundary1 restrictClass
        rw [xorList_congr (k + 1) _ (fun _ => false), xorList_false]
        intro j _
        rw [if_neg (by omega)]
    · intro α β hα hβ h
      funext i
      have := congrFun h i
      unfold restrictClass at this
      split_ifs at this with hi
      · exact this
      · rw [hα.1 i (by omega), hβ.1 i (by omega)]
  · refine ⟨?_, ?_⟩
    · intro β hβ
      obtain ⟨hs, hc⟩ := hβ
      have hn : β n = false := by
        unfold coboundary1 at hc
        simpa [xorList] using hc
      have hs' : ∀ i, n ≤ i → β i = false := by
        intro i hi
        rcases Nat.eq_or_lt_of_le hi with h | h
        · rw [← h]; exact hn
        · exact hs i (by omega)
      refine ⟨β, ⟨fun i hi => hs' i (by omega), cob0 β⟩, ?_⟩
      funext i
      unfold restrictClass
      split_ifs with h
      · rfl
      · exact (hs' i (by omega)).symm
    · congr 1; unfold eulerChar; omega
