-- Upstream: statements/mo-283962.lean (declaration OMA.S_mo_283962.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_283962
import Mathlib

open OMA.S_mo_283962

namespace SB283962

lemma finSum_eq {K : Type} [Field K] : ∀ {m : Nat} (f : Fin m → K), finSum f = ∑ i, f i
  | 0, f => by simp [finSum]
  | m + 1, f => by rw [finSum, finSum_eq, Fin.sum_univ_succ]

lemma part1 (K : Type) [Field K] (n : Nat) (a : Fin (n + 1) → K) (ha : InOpenSimplex n a) :
      (∀ t : K, finSum (starrCurve n a t) = 1) ∧
      (∀ t1 t2 : K, starrCurve n a t1 ⟨n, by omega⟩ = starrCurve n a t2 ⟨n, by omega⟩ → t1 = t2) ∧
      (∀ (t : K) (j : Fin (n + 2)), j.1 < n → starrCurve n a t j ≠ 0) ∧
      (∀ t : K, starrCurve n a t ⟨n, by omega⟩ = 0 ↔ t = 0) ∧
      (∀ t : K, starrCurve n a t ⟨n + 1, by omega⟩ = 0 ↔ t = 1) ∧
      starrCurve n a 0 = faceEmbedN n a ∧
      starrCurve n a 1 = faceEmbedLast n a ∧
      altSign n + altSign (n + 1) = 0 := by
  obtain ⟨hs, hz⟩ := ha
  have hn : a ⟨n, by omega⟩ ≠ 0 := hz _
  have cn : ∀ t, starrCurve n a t ⟨n, by omega⟩ = a ⟨n, by omega⟩ * t := by
    intro t; simp [starrCurve]
  have cl : ∀ t, starrCurve n a t ⟨n + 1, by omega⟩ = a ⟨n, by omega⟩ * (1 - t) := by
    intro t; simp [starrCurve]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    rw [finSum_eq] at hs ⊢
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at ⊢
    rw [Fin.sum_univ_castSucc] at hs
    have e1 : ∀ i : Fin n, starrCurve n a t i.castSucc.castSucc = a i.castSucc := by
      intro i
      have hi : (i.castSucc.castSucc : Fin (n + 2)).1 < n := by simp
      simp only [starrCurve, dif_pos hi]; rfl
    have e2 : starrCurve n a t (Fin.last n).castSucc = a ⟨n, by omega⟩ * t := cn t
    have e3 : starrCurve n a t (Fin.last (n + 1)) = a ⟨n, by omega⟩ * (1 - t) := cl t
    have e4 : a (Fin.last n) = a ⟨n, by omega⟩ := rfl
    rw [Finset.sum_congr rfl (fun i _ => e1 i), e2, e3]
    rw [e4] at hs
    linear_combination hs
  · intro t1 t2 h
    rw [cn, cn] at h
    exact mul_left_cancel₀ hn h
  · intro t j hj
    simp only [starrCurve, dif_pos hj]
    exact hz _
  · intro t
    rw [cn]; simp [hn]
  · intro t
    rw [cl]
    constructor
    · intro h
      rcases mul_eq_zero.1 h with h | h
      · exact absurd h hn
      · exact (sub_eq_zero.1 h).symm
    · rintro rfl; simp
  · funext j
    simp only [starrCurve, faceEmbedN]
    split_ifs with h1 h2 <;> simp
  · funext j
    simp only [starrCurve, faceEmbedLast]
    by_cases h1 : j.1 < n
    · rw [dif_pos h1, dif_pos (by omega)]
    · by_cases h2 : j.1 = n
      · rw [dif_neg h1, if_pos h2, dif_pos (by omega), mul_one]; congr 1; exact Fin.ext h2.symm
      · rw [dif_neg h1, if_neg h2, dif_neg (by omega)]; simp
  · simp only [altSign]; split_ifs <;> omega

lemma part2 (K : Type) [Field K] (X A : Type) (x0 : X) (hX : StronglyA1Connected K X) :
      (∀ c : HigherCycle Unit A, piPush (iPush x0 c) = c) ∧
      (∀ c : HigherCycle X A, HigherChowEquiv K c (iPush x0 (piPush c))) ∧
      (∀ c1 c2 : HigherCycle X A, HigherChowEquiv K c1 c2 → piPush c1 = piPush c2) ∧
      (∀ c : HigherCycle X A, piPush c = [] → HigherChowEquiv K c []) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c
    induction c with
    | nil => rfl
    | cons t rest ih =>
      obtain ⟨m, ⟨⟩, b⟩ := t
      simp [iPush, piPush, ih]
  · intro c
    induction c with
    | nil => exact HigherChowEquiv.refl _
    | cons t rest ih =>
      obtain ⟨m, x, b⟩ := t
      obtain ⟨u, hu0, hu1⟩ := hX x x0
      simp only [piPush, iPush]
      exact (HigherChowEquiv.starrBoundary m x x0 b rest u hu0 hu1).trans
        (HigherChowEquiv.cons_congr _ ih)
  · intro c1 c2 h
    induction h with
    | refl => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
    | starrBoundary => simp [piPush]
    | cons_congr t _ ih =>
      obtain ⟨m, x, b⟩ := t
      simp [piPush, ih]
  · intro c hc
    cases c with
    | nil => exact HigherChowEquiv.refl _
    | cons t rest =>
      obtain ⟨m, x, b⟩ := t
      simp [piPush] at hc

end SB283962

open SB283962 in
theorem OMA.solution : type_of% @OMA.S_mo_283962.main := by
  refine ⟨part1, part2, fun n degs => ?_⟩
  simp only [ciAntiKDeg]
  push_cast
  omega
