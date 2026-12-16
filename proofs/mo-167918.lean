-- Upstream: statements/mo-167918.lean (declaration OMA.S_mo_167918.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_167918
import Mathlib

open OMA.S_mo_167918

namespace OMA.Aux_mo_167918

theorem closed_smul (H : AddSubgroup ℤ_[2]) (hH : IsClosed (H : Set ℤ_[2])) (h : ℤ_[2])
    (hh : h ∈ H) (r : ℤ_[2]) : r * h ∈ H := by
  have hc : IsClosed {r : ℤ_[2] | r * h ∈ H} :=
    hH.preimage (continuous_id.mul continuous_const)
  refine PadicInt.denseRange_intCast.induction_on r hc ?_
  intro z
  show (z : ℤ_[2]) * h ∈ H
  rw [← zsmul_eq_mul]
  exact H.zsmul_mem hh z

def toIdeal (H : AddSubgroup ℤ_[2]) (hH : IsClosed (H : Set ℤ_[2])) : Ideal ℤ_[2] where
  carrier := H
  add_mem' := H.add_mem
  zero_mem' := H.zero_mem
  smul_mem' := fun r h hh => closed_smul H hH h hh r

theorem mem_toIdeal (H : AddSubgroup ℤ_[2]) (hH : IsClosed (H : Set ℤ_[2])) (x : ℤ_[2]) :
    x ∈ toIdeal H hH ↔ x ∈ H := Iff.rfl

theorem rank_one (H : AddSubgroup ℤ_[2]) (hH : IsClosed (H : Set ℤ_[2])) (g : ℤ_[2])
    (hg : g ≠ 0) (hmem : ∀ x, x ∈ H ↔ ∃ r, r * g = x) : HasRank H 1 := by
  have hgH : g ∈ H := (hmem g).2 ⟨1, one_mul g⟩
  constructor
  · refine ⟨{g}, by simp, ?_⟩
    simp only [Finset.coe_singleton, ← AddSubgroup.zmultiples_eq_closure]
    apply le_antisymm
    · apply AddSubgroup.topologicalClosure_minimal _ _ hH
      rw [AddSubgroup.zmultiples_le]
      exact hgH
    · intro x hx
      obtain ⟨r, rfl⟩ := (hmem x).1 hx
      have hc : IsClosed {r : ℤ_[2] |
          r * g ∈ (AddSubgroup.zmultiples g).topologicalClosure} :=
        (AddSubgroup.isClosed_topologicalClosure _).preimage
          (continuous_id.mul continuous_const)
      refine PadicInt.denseRange_intCast.induction_on r hc ?_
      intro z
      show (z : ℤ_[2]) * g ∈ _
      apply AddSubgroup.le_topologicalClosure
      rw [← zsmul_eq_mul]
      exact AddSubgroup.zsmul_mem _ (AddSubgroup.mem_zmultiples g) z
  · intro S hS
    by_contra hlt
    have hS0 : S = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hS0
    have : g ∈ (AddSubgroup.closure ((∅ : Finset ℤ_[2]) : Set ℤ_[2])).topologicalClosure := by
      rw [hS]; exact hgH
    rw [← SetLike.mem_coe, AddSubgroup.topologicalClosure_coe] at this
    simp only [Finset.coe_empty, AddSubgroup.closure_empty, AddSubgroup.coe_bot,
      closure_singleton] at this
    exact hg this

theorem closed_ne_bot (H : AddSubgroup ℤ_[2]) (hH : IsClosed (H : Set ℤ_[2])) (h : H ≠ ⊥) :
    ∃ k : ℕ, ∀ x, x ∈ H ↔ x ∈ (Ideal.span {((2 : ℕ) : ℤ_[2]) ^ k} : Ideal ℤ_[2]) := by
  have hI : toIdeal H hH ≠ ⊥ := by
    intro hI
    apply h
    rw [eq_bot_iff]
    intro x hx
    have : x ∈ toIdeal H hH := hx
    rw [hI] at this
    exact this
  obtain ⟨k, hk⟩ := PadicInt.ideal_eq_span_pow_p hI
  exact ⟨k, fun x => by rw [← mem_toIdeal H hH, hk]⟩

end OMA.Aux_mo_167918

open OMA.Aux_mo_167918 in
theorem OMA.solution : type_of% @OMA.S_mo_167918.main := by
  refine ⟨ℤ_[2], inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    ?_, ?_, ?_, ?_, ?_⟩
  · infer_instance
  · exact Infinite.of_injective (fun n : ℕ => (n : ℤ_[2])) Nat.cast_injective
  · intro H hmono hcl
    have hN : IsNoetherian ℤ_[2] ℤ_[2] := inferInstance
    obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr hN
      ⟨fun i => toIdeal (H i) (hcl i), fun i j hij x hx => hmono hij hx⟩
    refine ⟨n, fun m hm => ?_⟩
    have := hn m hm
    ext x
    exact SetLike.ext_iff.mp this x
  · intro N _ hNc hN
    obtain ⟨k, hk⟩ := closed_ne_bot N hNc hN
    have : (N : Set ℤ_[2]) = Metric.closedBall 0 ((2 : ℕ) ^ (-(k : ℤ)) : ℝ) := by
      ext x
      rw [SetLike.mem_coe, hk, Metric.mem_closedBall, dist_zero_right]
      exact (PadicInt.norm_le_pow_iff_mem_span_pow x k).symm
    rw [this]
    exact IsUltrametricDist.isOpen_closedBall _ (by positivity)
  · refine ⟨1, rank_one ⊤ isClosed_univ 1 one_ne_zero (fun x => ⟨fun _ => ⟨x, mul_one x⟩,
      fun _ => AddSubgroup.mem_top x⟩), ?_⟩
    intro H hHo
    have hHc : IsClosed (H : Set ℤ_[2]) := AddSubgroup.isClosed_of_isOpen H hHo
    have hne : H ≠ ⊥ := by
      intro hb
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hHo 0 H.zero_mem
      obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (show (1 / 2 : ℝ) < 1 by norm_num)
      have hmem : ((2 : ℕ) : ℤ_[2]) ^ k ∈ H := by
        apply hball
        rw [Metric.mem_ball, dist_zero_right, PadicInt.norm_p_pow]
        have e2 : ((2 : ℕ) : ℝ) ^ (-(k : ℤ)) = (1 / 2 : ℝ) ^ k := by
          rw [zpow_neg, zpow_natCast, one_div, inv_pow]; norm_num
        rw [e2]; exact hk
      rw [hb, AddSubgroup.mem_bot] at hmem
      exact pow_ne_zero k (by exact_mod_cast (show (2 : ℕ) ≠ 0 by norm_num)) hmem
    obtain ⟨k, hk⟩ := closed_ne_bot H hHc hne
    refine ⟨1, rank_one H hHc (((2 : ℕ) : ℤ_[2]) ^ k)
      (pow_ne_zero k (by exact_mod_cast (show (2 : ℕ) ≠ 0 by norm_num))) ?_, by simp⟩
    intro x
    rw [hk, Ideal.mem_span_singleton']
