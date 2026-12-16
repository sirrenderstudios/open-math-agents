-- Upstream: statements/mo-404857.lean (declaration OMA.S_mo_404857.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_404857
import Mathlib

open OMA.S_mo_404857

namespace OMA.P_mo_404857

theorem evalMonom_add : ∀ {n : Nat} (a b : Monom n) (x : Fin n → Int),
    evalMonom (monomAdd a b) x = evalMonom a x * evalMonom b x
  | 0, _, _, _ => by simp [evalMonom]
  | n + 1, a, b, x => by
    simp only [evalMonom]
    rw [show (fun i : Fin n => monomAdd a b i.succ) =
      monomAdd (fun i : Fin n => a i.succ) (fun i => b i.succ) from rfl, evalMonom_add]
    simp only [monomAdd, pow_add]
    ring

theorem eval_append {n : Nat} (p q : SPoly n) (x : Fin n → Int) :
    evalSPoly (p ++ q) x = evalSPoly p x + evalSPoly q x := by
  induction p with
  | nil => simp [evalSPoly]
  | cons t rest ih =>
    obtain ⟨m, c⟩ := t
    simp only [List.cons_append, evalSPoly, ih]
    ring

theorem eval_mulMonom {n : Nat} (m : Monom n) (p : SPoly n) (x : Fin n → Int) :
    evalSPoly (spMulMonom m p) x = evalMonom m x * evalSPoly p x := by
  induction p with
  | nil => simp [spMulMonom, evalSPoly]
  | cons t rest ih =>
    obtain ⟨m', c⟩ := t
    simp only [spMulMonom, List.map_cons, evalSPoly] at ih ⊢
    rw [ih, evalMonom_add]
    ring

theorem eval_neg {n : Nat} (p : SPoly n) (x : Fin n → Int) :
    evalSPoly (spNeg p) x = - evalSPoly p x := by
  induction p with
  | nil => simp [spNeg, evalSPoly]
  | cons t rest ih =>
    obtain ⟨m', c⟩ := t
    simp only [spNeg, List.map_cons, evalSPoly] at ih ⊢
    rw [ih]
    ring

theorem nk_lt (k : Nat) (hk : 1 ≤ k) : ∀ n, 4 * k ≤ n → n * k < 2 ^ n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    have h1 : k < 2 ^ k := Nat.lt_two_pow_self
    have h2 : k * k < 2 ^ k * 2 ^ k := Nat.mul_lt_mul'' h1 h1
    have h3 : 4 ≤ 2 ^ k * 2 ^ k := by
      have : 2 ≤ 2 ^ k := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
      nlinarith
    have e : 2 ^ (4 * k) = (2 ^ k * 2 ^ k) * (2 ^ k * 2 ^ k) := by
      rw [← pow_add, ← pow_add]; ring_nf
    rw [e]
    nlinarith
  | succ n hn ih =>
    rw [pow_succ]
    nlinarith

end OMA.P_mo_404857

open OMA.P_mo_404857 in
theorem OMA.solution : type_of% @OMA.S_mo_404857.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n a b c
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rintro ⟨i, hi, _⟩; exact lt_irrefl _ hi
    · rintro ⟨i, hi, hi'⟩ ⟨j, hj, hj'⟩
      rcases lt_trichotomy i.val j.val with h | h | h
      · refine ⟨i, ?_, ?_⟩
        · rw [← hj' i h]; exact hi
        · intro l hl; rw [hi' l hl, hj' l (by omega)]
      · have : i = j := Fin.ext h
        subst this
        exact ⟨i, lt_trans hi hj, fun l hl => by rw [hi' l hl, hj' l hl]⟩
      · refine ⟨j, ?_, ?_⟩
        · rw [hi' j h]; exact hj
        · intro l hl; rw [hi' l (by omega), hj' l hl]
    · by_cases hab : a = b
      · exact Or.inr (Or.inl hab)
      · have hS : (Finset.univ.filter (fun i => a i ≠ b i)).Nonempty := by
          by_contra hne
          apply hab
          funext i
          by_contra h
          exact hne ⟨i, by simp [h]⟩
        set i := (Finset.univ.filter (fun i => a i ≠ b i)).min' hS with hi
        have hmem := Finset.min'_mem _ hS
        rw [← hi] at hmem
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        have hbefore : ∀ j : Fin n, j.val < i.val → a j = b j := by
          intro j hj
          by_contra h
          have : i ≤ j := by
            rw [hi]; apply Finset.min'_le; simp [h]
          exact absurd (Fin.le_def.mp this) (by omega)
        rcases lt_or_gt_of_ne hmem with h | h
        · exact Or.inl ⟨i, h, hbefore⟩
        · exact Or.inr (Or.inr ⟨i, h, fun j hj => (hbefore j hj).symm⟩)
    · rintro ⟨i, hi, hi'⟩
      refine ⟨i, ?_, ?_⟩
      · simp only [monomAdd]; omega
      · intro j hj; simp only [monomAdd]; rw [hi' j hj]
    · constructor
      · intro h; funext i; simp only [monomLcm, monomAdd]
        rcases h i with h | h <;> rw [h] <;> simp
      · intro h i
        have := congrFun h i
        simp only [monomLcm, monomAdd] at this
        omega
  · intro n α β ftail gtail x hcop
    have e1 : monomSub (monomLcm α β) α = β := by
      funext i; simp only [monomSub, monomLcm]; rcases hcop i with h | h <;> rw [h] <;> simp
    have e2 : monomSub (monomLcm α β) β = α := by
      funext i; simp only [monomSub, monomLcm]; rcases hcop i with h | h <;> rw [h] <;> simp
    unfold sPoly
    rw [e1, e2, eval_append, eval_neg, eval_mulMonom, eval_mulMonom]
    simp only [evalSPoly]
    ring
  · intro d n hd hn
    refine ⟨Nat.lt_pow_self (by omega), ?_⟩
    exact Nat.pow_lt_pow_right (by omega) Nat.lt_two_pow_self
  · intro d k hd hk
    refine ⟨4 * k, fun n hn => ?_⟩
    unfold bezoutBound mayrMeyerBound
    rw [← pow_mul]
    exact Nat.pow_lt_pow_right (by omega) (nk_lt k hk n hn)
