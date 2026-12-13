-- Upstream: statements/mo-448616.lean (declaration OMA.S_mo_448616.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_448616
import Mathlib

open OMA.S_mo_448616

theorem OMA.solution : type_of% @OMA.S_mo_448616.main := by
  have helper : ∀ {R : Type _} [Ring R] (a b c d A B C E t : R),
      E * a + -(B * c) = 1 → E * b = B * d → C * a = A * c → A * d + -(C * b) = 1 →
      a * E + -(b * C) = 1 → a * B = b * A → c * E = d * C → d * A + -(c * B) = 1 →
      ((E + -(t * C)) * a + -((B + -(t * A)) * c) = 1 ∧
       (E + -(t * C)) * (b + -(a * t)) = (B + -(t * A)) * (d + -(c * t)) ∧
       C * a = A * c ∧
       A * (d + -(c * t)) + -(C * (b + -(a * t))) = 1 ∧
       a * (E + -(t * C)) + -((b + -(a * t)) * C) = 1 ∧
       a * (B + -(t * A)) = (b + -(a * t)) * A ∧
       c * (E + -(t * C)) = (d + -(c * t)) * C ∧
       (d + -(c * t)) * A + -(c * (B + -(t * A))) = 1) := by
    intro R _ a b c d A B C E t h1 h2 h3 h4 h5 h6 h7 h8
    refine ⟨?_, ?_, h3, ?_, ?_, ?_, ?_, ?_⟩
    · linear_combination (norm := noncomm_ring) h1 - t * h3
    · linear_combination (norm := noncomm_ring) h2 - h1 * t + t * h4 + t * h3 * t
    · linear_combination (norm := noncomm_ring) h4 + h3 * t
    · linear_combination (norm := noncomm_ring) h5
    · linear_combination (norm := noncomm_ring) h6
    · linear_combination (norm := noncomm_ring) h7
    · linear_combination (norm := noncomm_ring) h8
  refine ⟨?_, ?_, ?_⟩
  · intro R add mul neg zero one dual hassoc hcomm hzero hnegc hmassoc h1mul hmul1 h0mul hmul0
      hl hr hnn hnadd hmn hnm hdadd hdneg hdmul hd1 hd0 a b c d t hS ht
    have hneg0 : neg zero = zero := by
      have h := hnegc zero
      rw [hcomm, hzero] at h
      exact h
    have hdb : dual (add b (neg (mul a t))) = add (dual b) (neg (mul t (dual a))) := by
      rw [hdadd, hdneg, hdmul, ht]
    have hdd : dual (add d (neg (mul c t))) = add (dual d) (neg (mul t (dual c))) := by
      rw [hdadd, hdneg, hdmul, ht]
    have hcancel : ∀ x y : R, add x (add y (neg x)) = y := by
      intro x y
      rw [hcomm, hassoc, hcomm (neg x), hnegc, hzero]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold IsSymp
      simp only [hd1, hd0, ht, hmul1, h1mul, hmul0, h0mul, hneg0, hzero, and_self]
    · letI inst : Ring R :=
        { add := add, zero := zero, mul := mul, one := one, neg := neg
          add_assoc := hassoc
          zero_add := fun x => (hcomm zero x).trans (hzero x)
          add_zero := hzero
          add_comm := hcomm
          nsmul := @nsmulRec R ⟨zero⟩ ⟨add⟩
          zsmul := @zsmulRec R ⟨zero⟩ ⟨add⟩ ⟨neg⟩ (@nsmulRec R ⟨zero⟩ ⟨add⟩)
          nsmul_zero := fun _ => rfl
          nsmul_succ := fun _ _ => rfl
          zsmul_zero' := fun _ => rfl
          zsmul_succ' := fun _ _ => rfl
          zsmul_neg' := fun _ _ => rfl
          neg_add_cancel := fun x => (hcomm (neg x) x).trans (hnegc x)
          left_distrib := hl
          right_distrib := hr
          zero_mul := h0mul
          mul_zero := hmul0
          mul_assoc := hmassoc
          one_mul := h1mul
          mul_one := hmul1 }
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hS
      unfold IsSymp
      rw [hdb, hdd]
      exact @helper R inst a b c d (dual a) (dual b) (dual c) (dual d) t h1 h2 h3 h4 h5 h6 h7 h8
    · rw [hmul1, hmul0, hzero]
    · rw [hmul1, hcancel]
    · rw [hmul1, hmul0, hzero]
    · rw [hmul1, hcancel]
  · intro a b c d h
    by_cases hb : b - a = 0
    · refine ⟨-1, by norm_num, ?_, by linarith, by ring, by ring⟩
      intro h2
      have ha : a = 0 := by linarith
      have hb0 : b = 0 := by linarith
      rw [ha, hb0] at h
      norm_num at h
    · refine ⟨1, by norm_num, ?_, by linarith, by ring, by ring⟩
      rwa [mul_one]
  · intro mI mZ a b c d
    refine ⟨by unfold IsSymp; decide, by decide, _, _, rfl, rfl, by unfold IsSymp; decide,
      by unfold IsSymp; decide, by decide, by decide⟩
