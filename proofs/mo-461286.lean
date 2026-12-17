-- Upstream: statements/mo-461286.lean (declaration OMA.S_mo_461286.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_461286
import Mathlib

open OMA.S_mo_461286

namespace OMA.H461286
open Filter Topology

def D0 : HigherRankData where
  classes _ := Unit
  twist _ x := x
  unramified _ _ := True
  satake _ _ _ := 0

noncomputable def chi (e : ℂ) : HeckeCharacter where
  conductor := 1
  positive := one_pos
  character := 1
  primitive := DirichletCharacter.isPrimitive_one_level_one
  exponent := e

lemma zeta_mero : MeromorphicOn riemannZeta Set.univ := by
  intro s _
  by_cases hs : s = 1
  · subst hs
    refine ⟨2, ?_⟩
    apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact ((differentiableAt_id.sub_const 1).pow 2).smul (differentiableAt_riemannZeta hz)
    · rw [← continuousWithinAt_compl_self, ContinuousWithinAt]
      have h1 : Tendsto (fun z : ℂ => (z - 1) * ((z - 1) * riemannZeta z)) (𝓝[≠] 1)
          (𝓝 ((1 - 1) * 1)) :=
        ((tendsto_nhdsWithin_of_tendsto_nhds
          ((continuous_id.sub continuous_const).tendsto 1))).mul riemannZeta_residue_one
      simp only [sub_self, zero_mul, smul_eq_mul, zero_pow two_ne_zero] at h1 ⊢
      refine h1.congr fun z => ?_
      ring
  · exact ((differentiableOn_riemannZeta).analyticAt
      (isOpen_compl_singleton.mem_nhds hs)).meromorphicAt

lemma zeta_not_analytic : ¬ AnalyticAt ℂ riemannZeta 1 := by
  intro h
  have hc := h.continuousAt
  have h1 : Tendsto (fun z : ℂ => (z - 1) * riemannZeta z) (𝓝[≠] 1)
      (𝓝 ((1 - 1) * riemannZeta 1)) :=
    tendsto_nhdsWithin_of_tendsto_nhds
      (((continuous_id.sub continuous_const).tendsto 1).mul hc)
  rw [sub_self, zero_mul] at h1
  exact zero_ne_one (tendsto_nhds_unique h1 riemannZeta_residue_one)

end OMA.H461286

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_461286.main) := by
  intro hmain
  have hC := @hmain OMA.H461286.D0 0 0 (OMA.H461286.chi (1 / 2)) (OMA.H461286.chi (-1 / 2))
  have hnt : NoTwist OMA.H461286.D0 (n := 0) (m := 0) (OMA.H461286.chi (1 / 2))
      (OMA.H461286.chi (-1 / 2)) := by
    intro h t heq
    have := congrArg (fun χ : HeckeCharacter => χ.exponent.re) heq
    simp [OMA.S_mo_461286.twist, OMA.H461286.chi] at this
    norm_num at this
  have hu : ∀ e (x : ZMod (OMA.H461286.chi e).conductor), (OMA.H461286.chi e).character x = 1 :=
    fun e x => MulChar.one_apply
      (@isUnit_of_subsingleton _ _ (inferInstanceAs (Subsingleton (ZMod 1))) x)
  have hlf : ∀ (p : Nat.Primes) (s : ℂ), localFactor OMA.H461286.D0 (n := 0) (m := 0)
      (OMA.H461286.chi (1 / 2)) (OMA.H461286.chi (-1 / 2)) p s = (1 - (p : ℂ) ^ (-s))⁻¹ := by
    intro p s
    have hp0 : ((p : ℕ) : ℂ) ≠ 0 := by exact_mod_cast p.2.ne_zero
    have hpow : ((p : ℕ) : ℂ) ^ (-(1 / 2 : ℂ)) * ((p : ℕ) : ℂ) ^ (-(-1 / 2 : ℂ)) = 1 := by
      rw [← Complex.cpow_add _ _ hp0]; norm_num
    simp only [localFactor, satake, Fin.prod_univ_one]
    rw [hu, hu, one_mul, one_mul]
    simp only [OMA.H461286.chi]
    rw [hpow, one_mul]
    simp
  have hcont : IsContinuation OMA.H461286.D0 (n := 0) (m := 0) (OMA.H461286.chi (1 / 2))
      (OMA.H461286.chi (-1 / 2)) ∅ riemannZeta := by
    refine ⟨OMA.H461286.zeta_mero, 1, fun s hs => ?_⟩
    simp only [hlf]
    have e := (Equiv.subtypeUnivEquiv (p := fun p : Nat.Primes => p ∉ (∅ : Finset Nat.Primes))
      (fun p => Finset.notMem_empty p)).hasProd_iff
      (f := fun p : Nat.Primes => (1 - (p : ℂ) ^ (-s))⁻¹) (a := riemannZeta s)
    exact e.mpr (riemannZeta_eulerProduct_hasProd hs)
  have hun : ∀ p, p ∉ (∅ : Finset Nat.Primes) →
      unramified OMA.H461286.D0 (n := 0) (OMA.H461286.chi (1 / 2)) p ∧
      unramified OMA.H461286.D0 (n := 0) (OMA.H461286.chi (-1 / 2)) p := by
    intro p _
    have : ¬ (p : ℕ) ∣ 1 := p.2.not_dvd_one
    exact ⟨this, this⟩
  exact OMA.H461286.zeta_not_analytic (hC hnt ∅ hun riemannZeta hcont 1 (by simp))
