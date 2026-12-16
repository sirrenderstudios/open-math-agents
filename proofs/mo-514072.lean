-- Upstream: statements/mo-514072.lean (declaration OMA.S_mo_514072.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_514072
import Mathlib

open OMA.S_mo_514072

namespace OMA.Aux_mo_514072

theorem trace_id_inst {K : Type*} [Field K] (inst : Algebra K K)
    (h : ∀ x, @algebraMap K K _ _ inst x = x) (x : K) : @Algebra.trace K K _ _ inst x = x := by
  have : inst = Algebra.id K := Algebra.algebra_ext _ _ h
  subst this
  exact Algebra.trace_self_apply x

theorem diff_top (p : ℕ) [Fact p.Prime] : differentIdeal ℤ_[p] ℤ_[p] = ⊤ := by
  rw [Ideal.eq_top_iff_one, differentIdeal, Submodule.mem_comap, Algebra.linearMap_apply,
    map_one, Submodule.mem_div_iff_forall_mul_mem]
  intro y hy
  rw [one_mul]
  have h := Submodule.mem_one.mp (hy 1 (Submodule.mem_one.mpr ⟨1, map_one _⟩))
  have e : ∀ z, @Algebra.trace (FractionRing ℤ_[p]) (FractionRing ℤ_[p]) _ _
      (FractionRing.liftAlgebra ℤ_[p] (FractionRing ℤ_[p])) z = z :=
    trace_id_inst _ (fun x => IsLocalization.lift_id x)
  obtain ⟨a, ha⟩ := h
  exact Submodule.mem_one.mpr ⟨a, ha.trans ((e (y * 1)).trans (mul_one y))⟩

end OMA.Aux_mo_514072

open OMA.Aux_mo_514072 in
theorem OMA.solution : type_of% @OMA.S_mo_514072.main := by
  have hf : ∀ s : ℂ, finiteFactor s = fun _ => 1 := by
    intro s
    funext q
    have : Fact (Nat.Prime q.val) := ⟨q.property⟩
    simp only [finiteFactor]
    rw [diff_top q.val]
    simp [Submodule.cardQuot_top]
  refine ⟨fun p _ => diff_top p, fun s => by rw [hf s]; exact hasProd_one, ?_⟩
  intro s hs hs1
  have e : riemannZeta (1 - s) = (2 : ℂ) ^ (1 - s) * (Real.pi : ℂ) ^ (-s) *
      Complex.cos (Real.pi * s / 2) * Complex.Gamma s * riemannZeta s := by
    rw [riemannZeta_one_sub hs hs1]
    have h2 : ((2 : ℂ) * Real.pi) ^ (-s) = (2 : ℂ) ^ (-s) * (Real.pi : ℂ) ^ (-s) := by
      have := Complex.mul_cpow_ofReal_nonneg (by norm_num : (0 : ℝ) ≤ 2) Real.pi_pos.le (-s)
      simpa using this
    have h3 : (2 : ℂ) ^ (1 - s) = 2 * (2 : ℂ) ^ (-s) := by
      rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num), Complex.cpow_one]
    rw [h2, h3]
    ring
  rw [hf s, tprod_one]
  intro arch
  rw [mul_one]
  exact ⟨e, e⟩
