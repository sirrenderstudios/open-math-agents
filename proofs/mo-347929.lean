-- Upstream: statements/mo-347929.lean (declaration OMA.S_mo_347929.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_347929
import Mathlib

open OMA.S_mo_347929

theorem OMA.solution : type_of% @OMA.S_mo_347929.main := by
  intro X Y Z _ _ _ _ f g Kf Kfi Kg Kgi hf hfi hg hgi
  have key : ∀ (A B : Type) [MetricSpace A] [MetricSpace B] [Nontrivial A] (f : A ≃ B)
      (K K' : NNReal), LipschitzWith K f → LipschitzWith K' f.symm → 1 ≤ (K : ℝ) * K' := by
    intro A B _ _ _ f K K' hK hK'
    obtain ⟨x, y, hxy⟩ := exists_pair_ne A
    have hd : 0 < dist x y := dist_pos.2 hxy
    have a := hK.dist_le_mul x y
    have b := hK'.dist_le_mul (f x) (f y)
    simp only [Equiv.symm_apply_apply] at b
    have c : dist x y * 1 ≤ dist x y * ((K : ℝ) * K') := by
      nlinarith [mul_le_mul_of_nonneg_left a (NNReal.coe_nonneg K')]
    exact le_of_mul_le_mul_left c hd
  have pos : ∀ a b : NNReal, 1 ≤ (a : ℝ) * b → 0 < (a : ℝ) ∧ 0 < (b : ℝ) := by
    intro a b h
    constructor
    · by_contra hc
      have : (a : ℝ) = 0 := le_antisymm (not_lt.1 hc) (NNReal.coe_nonneg a)
      rw [this] at h
      norm_num at h
    · by_contra hc
      have : (b : ℝ) = 0 := le_antisymm (not_lt.1 hc) (NNReal.coe_nonneg b)
      rw [this] at h
      norm_num at h
  haveI : Nontrivial Y := f.symm.nontrivial
  have k1 := key X Y f Kf Kfi hf hfi
  have k2 := key Y Z g Kg Kgi hg hgi
  have one : ∀ a b : NNReal, 1 ≤ (a : ℝ) * b → 1 ≤ max (a : ℝ) b := by
    intro a b h
    by_contra hlt
    push_neg at hlt
    have h1 := max_lt_iff.1 hlt
    nlinarith [NNReal.coe_nonneg a, NNReal.coe_nonneg b, h1.1, h1.2]
  have ma := one _ _ k1
  have mb := one _ _ k2
  obtain ⟨hKf, hKfi⟩ := pos _ _ k1
  obtain ⟨hKg, hKgi⟩ := pos _ _ k2
  refine ⟨k1, Real.log_nonneg ma, hg.comp hf, hfi.comp hgi, ?_⟩
  have hpos : 0 < ((Kg * Kf : NNReal) : ℝ) := by
    rw [NNReal.coe_mul]; exact mul_pos hKg hKf
  have hmaxle : max ((Kg * Kf : NNReal) : ℝ) ((Kfi * Kgi : NNReal) : ℝ) ≤
      max (Kf : ℝ) (Kfi : ℝ) * max (Kg : ℝ) (Kgi : ℝ) := by
    rw [NNReal.coe_mul, NNReal.coe_mul]
    apply max_le
    · calc (Kg : ℝ) * Kf ≤ max (Kg : ℝ) Kgi * max (Kf : ℝ) Kfi :=
            mul_le_mul (le_max_left _ _) (le_max_left _ _) (NNReal.coe_nonneg Kf) (by linarith)
        _ = _ := mul_comm _ _
    · exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (NNReal.coe_nonneg Kgi) (by linarith)
  calc Real.log (max ((Kg * Kf : NNReal) : ℝ) ((Kfi * Kgi : NNReal) : ℝ))
      ≤ Real.log (max (Kf : ℝ) (Kfi : ℝ) * max (Kg : ℝ) (Kgi : ℝ)) :=
        Real.log_le_log (lt_max_of_lt_left hpos) hmaxle
    _ = Real.log (max (Kf : ℝ) (Kfi : ℝ)) + Real.log (max (Kg : ℝ) (Kgi : ℝ)) :=
        Real.log_mul (by linarith) (by linarith)
