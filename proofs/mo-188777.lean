-- Upstream: statements/mo-188777.lean (declaration OMA.S_mo_188777.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_188777
import Mathlib.Logic.Basic
import Mathlib

namespace OMA.S_mo_188777

theorem matext (p q : Int × Int) (h1 : p.1 = q.1) (h2 : p.2 = q.2) : p = q := Prod.ext h1 h2

theorem part1a : ∀ {G A : Type} (Gr : GroupData G) (R : RingData A) (act : G → A → A) (I : A → Prop),
        IsRingAction Gr R act → IsIdeal R I → (∀ g : G, ∀ a : A, I a → I (act g a)) →
        (∀ d : Nat, ∀ a : A, InIdealPow R I (d + 1) a → I a) ∧
        (∀ d : Nat, ∀ g : G, ∀ a : A, InIdealPow R I d a → InIdealPow R I d (act g a)) ∧
        (∀ (act' : Nat → G → A → A),
          (∀ g a, act' 0 g a = act g a) →
          (∀ d g, act' d g R.zero = R.zero) →
          (∀ d g x y, act' d g (R.add x y) = R.add (act' d g x) (act' d g y)) →
          (∀ d g a b, I a → InIdealPow R I d b →
            act' (d + 1) g (R.mul a b) = R.mul (act g a) (act' d g b)) →
          ∀ d g a, InIdealPow R I d a → act' d g a = act g a) := by
  intro G A Gr R act I hact hI hstab
  obtain ⟨_, _, hz, _, hadd, hmul⟩ := hact
  obtain ⟨Iz, Iadd, Imul⟩ := hI
  refine ⟨?_, ?_, ?_⟩
  · have key : ∀ n a, InIdealPow R I n a → ∀ d, n = d + 1 → I a := by
      intro n a h
      induction h with
      | zero_deg a => intro d hd; omega
      | zero_elem d => intro _ _; exact Iz
      | add_elem _ _ ihx ihy => intro d hd; exact Iadd _ _ (ihx d hd) (ihy d hd)
      | mul_step ha _ _ => intro _ _; exact Imul _ _ ha
    intro d a h
    exact key _ _ h d rfl
  · intro d g a h
    induction h with
    | zero_deg a => exact InIdealPow.zero_deg _
    | zero_elem d => rw [hz]; exact InIdealPow.zero_elem d
    | add_elem _ _ ihx ihy => rw [hadd]; exact InIdealPow.add_elem ihx ihy
    | mul_step ha _ ihb => rw [hmul]; exact InIdealPow.mul_step (hstab g _ ha) ihb
  · intro act' h0 hz' hadd' hmul' d g a h
    induction h with
    | zero_deg a => exact h0 g a
    | zero_elem d => rw [hz' d g, hz]
    | add_elem _ _ ihx ihy => rw [hadd', ihx, ihy, hadd]
    | mul_step ha hb ihb => rw [hmul' _ g _ _ ha hb, ihb, hmul]

theorem part1b : ∀ {G X X' Y : Type} (actX : G → X → X) (actX' : G → X' → X') (actY : G → Y → Y)
        (pi : X' → X) (U : X → Prop) (f : X → Y),
        (∀ g x', pi (actX' g x') = actX g (pi x')) →
        (∀ g x, U x → U (actX g x)) →
        (∀ g x, U x → f (actX g x) = actY g (f x)) →
        (∀ g x', U (pi x') → U (pi (actX' g x'))) ∧
        (∀ g x', U (pi x') → f (pi (actX' g x')) = actY g (f (pi x'))) := by
  intro G X X' Y actX actX' actY pi U f hpi hU hf
  refine ⟨fun g x' h => ?_, fun g x' h => ?_⟩
  · rw [hpi]; exact hU g _ h
  · rw [hpi]; exact hf g _ h

theorem part2 : (∀ M : Mat2, IsGL2 M → ∀ pt : (Int × Int) × (Int × Int),
        InBl0 pt → InBl0 (actBl0 M pt)) ∧
      (∀ M : Mat2, ∀ p q : Int × Int,
        projEquiv p q → projEquiv (actVec M p) (actVec M q)) ∧
      (∀ pt : (Int × Int) × (Int × Int), actBl0 matId pt = pt) ∧
      (∀ M N : Mat2, ∀ pt : (Int × Int) × (Int × Int),
        actBl0 (matMul M N) pt = actBl0 M (actBl0 N pt)) ∧
      (∀ M : Mat2, ∀ pt : (Int × Int) × (Int × Int),
        piBl0 (actBl0 M pt) = actVec M (piBl0 pt)) ∧
      (∀ pt : (Int × Int) × (Int × Int),
        InBl0 pt → piBl0 pt ≠ (0, 0) → projEquiv (projBl0 pt) (piBl0 pt)) ∧
      (∀ M : Mat2, ∀ pt : (Int × Int) × (Int × Int),
        projBl0 (actBl0 M pt) = actVec M (projBl0 pt)) := by
  have pe : ∀ M : Mat2, ∀ p q : Int × Int,
      projEquiv p q → projEquiv (actVec M p) (actVec M q) := by
    intro M p q h
    simp only [projEquiv, actVec] at h ⊢
    linear_combination (M.a * M.d - M.b * M.c) * h
  refine ⟨?_, pe, ?_, ?_, fun _ _ => rfl, ?_, fun _ _ => rfl⟩
  · rintro M hM ⟨x, v⟩ ⟨hv, hx⟩
    refine ⟨?_, ?_⟩
    · intro h0
      apply hv
      simp only [actBl0, actVec, Prod.mk.injEq] at h0
      obtain ⟨e1, e2⟩ := h0
      have hdet : M.a * M.d - M.b * M.c ≠ 0 := by
        rcases hM with h | h <;> simp only [matDet] at h <;> rw [h] <;> norm_num
      have k1 : (M.a * M.d - M.b * M.c) * v.1 = 0 := by
        linear_combination M.d * e1 - M.b * e2
      have k2 : (M.a * M.d - M.b * M.c) * v.2 = 0 := by
        linear_combination M.a * e2 - M.c * e1
      exact Prod.ext ((mul_eq_zero.mp k1).resolve_left hdet) ((mul_eq_zero.mp k2).resolve_left hdet)
    · exact pe M x v hx
  · rintro ⟨x, v⟩
    simp [actBl0, actVec, matId]
  · rintro M N ⟨x, v⟩
    simp only [actBl0, actVec, matMul, Prod.mk.injEq]
    refine ⟨⟨by ring, by ring⟩, ⟨by ring, by ring⟩⟩
  · rintro ⟨x, v⟩ ⟨_, hx⟩ _
    simp only [projEquiv, projBl0, piBl0]
    linarith

theorem part3 : IsGL2 rotMat ∧
      InBl0 ((0, 0), (1, 0)) ∧
      piBl0 ((0, 0), (1, 0)) = (0, 0) ∧
      actBl0 rotMat ((0, 0), (1, 0)) = ((0, 0), (0, 1)) ∧
      ¬ projEquiv (1, 0) (0, 1) ∧
      actVec rotMat (1, 0) ≠ (1, 0) := by
  refine ⟨Or.inl (by simp [matDet, rotMat]), ⟨by simp, by simp⟩, rfl,
    by simp [actBl0, actVec, rotMat], by simp [projEquiv], by simp [actVec, rotMat]⟩

end OMA.S_mo_188777

open OMA.S_mo_188777 in
theorem OMA.solution : type_of% @OMA.S_mo_188777.main := ⟨⟨part1a, part1b⟩, part2, part3⟩
