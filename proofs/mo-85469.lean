-- Upstream: statements/mo-85469.lean (declaration OMA.S_mo_85469.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_85469
import Mathlib

open OMA.S_mo_85469

namespace OMA.P_mo_85469

theorem dot_eq_sum : ∀ {d : Nat} (u v : Fin d → Int), dot u v = ∑ i, u i * v i
  | 0, _, _ => by simp [dot]
  | d + 1, u, v => by
    rw [dot, dot_eq_sum, Fin.sum_univ_castSucc, add_comm]
    rfl

theorem dot_neg_left {d : Nat} (u w : Fin d → Int) : dot (negVec u) w = - dot u w := by
  simp [dot_eq_sum, negVec, Finset.sum_neg_distrib]

theorem dot_neg_right {d : Nat} (u w : Fin d → Int) : dot u (negVec w) = - dot u w := by
  simp [dot_eq_sum, negVec, Finset.sum_neg_distrib]

theorem dot_smul_left {d : Nat} (k : Int) (u w : Fin d → Int) :
    dot (smulVec k u) w = k * dot u w := by
  simp [dot_eq_sum, smulVec, Finset.mul_sum, mul_assoc]

theorem dot_add_left {d : Nat} (u u' w : Fin d → Int) :
    dot (addVec u u') w = dot u w + dot u' w := by
  simp [dot_eq_sum, addVec, add_mul, Finset.sum_add_distrib]

theorem fold_le {α : Type} (f : α → Nat) (V : List α) (a C : Nat) :
    V.foldl (fun acc v => max acc (f v)) a ≤ C ↔ a ≤ C ∧ ∀ w ∈ V, f w ≤ C := by
  induction V generalizing a with
  | nil => simp
  | cons x rest ih =>
    simp only [List.foldl_cons, ih, max_le_iff, List.mem_cons, forall_eq_or_imp]
    tauto

theorem fold_cases {α : Type} (f : α → Nat) (V : List α) (a : Nat) :
    V.foldl (fun acc v => max acc (f v)) a = a ∨
      ∃ w ∈ V, V.foldl (fun acc v => max acc (f v)) a = f w := by
  induction V generalizing a with
  | nil => simp
  | cons x rest ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rcases ih (max a (f x)) with h | ⟨w, hw, h⟩
    · rw [h]
      rcases le_total a (f x) with h' | h'
      · right; exact ⟨x, Or.inl rfl, max_eq_right h'⟩
      · left; exact max_eq_left h'
    · right; exact ⟨w, Or.inr hw, h⟩

theorem tn_le {d : Nat} (V : List (Fin d → Int)) (u : Fin d → Int) (C : Nat) :
    thurstonNorm V u ≤ C ↔ ∀ w ∈ V, (dot u w).natAbs ≤ C := by
  unfold thurstonNorm
  rw [fold_le (fun v => (dot u v).natAbs)]
  simp

theorem le_tn {d : Nat} (V : List (Fin d → Int)) (u w : Fin d → Int) (hw : w ∈ V) :
    (dot u w).natAbs ≤ thurstonNorm V u :=
  (tn_le V u _).mp le_rfl w hw

theorem tn_cases {d : Nat} (V : List (Fin d → Int)) (u : Fin d → Int) :
    thurstonNorm V u = 0 ∨ ∃ w ∈ V, thurstonNorm V u = (dot u w).natAbs :=
  fold_cases (fun v => (dot u v).natAbs) V 0

theorem tn_face {d : Nat} (V : List (Fin d → Int)) (v : Fin d → Int)
    (hsym : ∀ w ∈ V, negVec w ∈ V) (hv : v ∈ V) (u : Fin d → Int) (hu : FaceCone V v u) :
    0 ≤ dot u v ∧ (thurstonNorm V u : Int) = dot u v := by
  have h0 : 0 ≤ dot u v := by
    have := hu _ (hsym v hv)
    rw [dot_neg_right] at this
    omega
  refine ⟨h0, ?_⟩
  have h1 : thurstonNorm V u ≤ (dot u v).natAbs := by
    rw [tn_le]
    intro w hw
    have a1 := hu w hw
    have a2 := hu _ (hsym w hw)
    rw [dot_neg_right] at a2
    omega
  have h2 := le_tn V u v hv
  have : thurstonNorm V u = (dot u v).natAbs := le_antisymm h1 h2
  rw [this]
  omega

end OMA.P_mo_85469

open OMA.P_mo_85469 in
theorem OMA.solution : type_of% @OMA.S_mo_85469.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro g b; unfold chiMinus; omega
  · intro d V u w k
    refine ⟨?_, ?_, ?_⟩
    · unfold thurstonNorm
      congr 1
      funext acc v
      rw [dot_neg_left, Int.natAbs_neg]
    · apply le_antisymm
      · rw [tn_le]
        intro w' hw'
        rw [dot_smul_left, Int.natAbs_mul]
        exact Nat.mul_le_mul_left _ (le_tn V u w' hw')
      · rcases tn_cases V u with h | ⟨w', hw', h⟩
        · rw [h]; simp
        · rw [h, ← Int.natAbs_mul, ← dot_smul_left]
          exact le_tn V _ w' hw'
    · rw [tn_le]
      intro w' hw'
      rw [dot_add_left]
      exact le_trans (Int.natAbs_add_le _ _)
        (Nat.add_le_add (le_tn V u w' hw') (le_tn V w w' hw'))
  · intro d V v hsym hv
    refine ⟨tn_face V v hsym hv, ?_, ?_⟩
    · intro u1 u2 h1 h2
      have hadd : FaceCone V v (addVec u1 u2) := by
        intro w hw
        rw [dot_add_left, dot_add_left]
        have := h1 w hw; have := h2 w hw; omega
      refine ⟨hadd, ?_⟩
      have a := (tn_face V v hsym hv _ hadd).2
      have b := (tn_face V v hsym hv _ h1).2
      have c := (tn_face V v hsym hv _ h2).2
      rw [dot_add_left] at a
      omega
    · intro k u hk hu w hw
      rw [dot_smul_left, dot_smul_left]
      exact mul_le_mul_of_nonneg_left (hu w hw) hk
  · intro d V v u w hu
    refine ⟨thurstonNorm V w + (dot w v).natAbs + 1, fun m hm w' hw' hne => ?_⟩
    rw [dot_add_left, dot_add_left, dot_smul_left, dot_smul_left]
    have g := hu w' hw' hne
    have t := le_tn V w w' hw'
    have hm' : ((thurstonNorm V w : Int) + ((dot w v).natAbs : Int) + 1) ≤ (m : Int) := by
      exact_mod_cast hm
    have e1 : (m : Int) * dot u w' + m ≤ m * dot u v := by
      have : (m : Int) * (dot u w' + 1) ≤ m * dot u v :=
        mul_le_mul_of_nonneg_left (by omega) (by positivity)
      linarith
    have t' : dot w w' ≤ (thurstonNorm V w : Int) := by
      have : ((dot w w').natAbs : Int) ≤ thurstonNorm V w := by exact_mod_cast t
      have := Int.le_natAbs (a := dot w w')
      omega
    have t'' : -((dot w v).natAbs : Int) ≤ dot w v := by
      omega
    linarith
  · intro u
    have hdot : ∀ a b : Int, dot u (vec2 a b) = u ⟨0, by decide⟩ * a + u ⟨1, by decide⟩ * b := by
      intro a b
      rw [dot_eq_sum, Fin.sum_univ_two]
      rfl
    set x := u ⟨0, by decide⟩
    set y := u ⟨1, by decide⟩
    refine ⟨?_, ?_⟩
    · unfold thurstonNorm whiteheadVerts
      simp only [List.foldl_cons, List.foldl_nil, hdot]
      omega
    · unfold OpenFaceCone whiteheadVerts
      simp only [List.mem_cons, List.mem_nil_iff, or_false, hdot]
      have n1 : vec2 1 (-1) ≠ vec2 1 1 := by
        intro h; have := congrFun h ⟨1, by decide⟩; simp [vec2] at this
      have n2 : vec2 (-1) 1 ≠ vec2 1 1 := by
        intro h; have := congrFun h ⟨0, by decide⟩; simp [vec2] at this
      have n3 : vec2 (-1) (-1) ≠ vec2 1 1 := by
        intro h; have := congrFun h ⟨0, by decide⟩; simp [vec2] at this
      constructor
      · intro h
        have a1 := h _ (Or.inr (Or.inl rfl)) n1
        have a2 := h _ (Or.inr (Or.inr (Or.inl rfl))) n2
        simp only [hdot] at a1 a2
        constructor <;> linarith
      · rintro ⟨h0, h1⟩ w hw hne
        rcases hw with rfl | rfl | rfl | rfl
        · exact absurd rfl hne
        all_goals (simp only [hdot]; linarith)
