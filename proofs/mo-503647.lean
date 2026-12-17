-- Upstream: statements/mo-503647.lean (declaration OMA.S_mo_503647.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_503647
import Mathlib

open OMA.S_mo_503647

namespace OMA.H503647

lemma winding_spec (b : BoundaryLog) :
    b.path 1 = b.path 0 + (winding b : ℂ) * (2 * Real.pi * Complex.I) :=
  Classical.choose_spec (Complex.exp_eq_exp_iff_exists_int.mp b.closedExp)

lemma winding_eq (s : DiscSection) (b : BoundaryLog)
    (h : ∀ t : ℝ, Complex.exp (b.path t) = s.value (circleParam t)) :
    winding b = s.exponent := by
  set other : ℝ → ℂ := fun t =>
    (s.exponent : ℂ) * ((t : ℂ) * periodC) + s.logUnit (circleParam t) with hother
  have hcirc : Continuous circleParam := by
    unfold circleParam; fun_prop
  have hcont : Continuous fun t => b.path t - other t := by
    have := s.cont
    exact b.cont.sub (by rw [hother]; fun_prop)
  have hexp : ∀ t, Complex.exp (b.path t - other t) = 1 := by
    intro t
    rw [Complex.exp_sub, h t, hother]
    simp only [DiscSection.value, Complex.exp_add, Complex.exp_int_mul, circleParam]
    have : Complex.exp (↑t * periodC) ^ s.exponent ≠ 0 := zpow_ne_zero _ (Complex.exp_ne_zero _)
    have h2 := Complex.exp_ne_zero (s.logUnit (Complex.exp (↑t * periodC)))
    field_simp
  have hconst := Complex.isCoveringMap_exp.const_of_comp hcont
    (fun a a' => by apply Subtype.ext; simp only; rw [hexp a, hexp a']) 1 0
  have hc1 : circleParam 1 = 1 := by
    simp [circleParam, periodC]
  have hc0 : circleParam 0 = 1 := by simp [circleParam]
  simp only [hother, hc1, hc0] at hconst
  have hw := winding_spec b
  have hP : periodC = 2 * Real.pi * Complex.I := rfl
  have key : ((winding b : ℂ) - s.exponent) * (2 * Real.pi * Complex.I) = 0 := by
    rw [hP] at hconst
    push_cast at hconst
    linear_combination hconst - hw
  have hne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have := (mul_eq_zero.mp key).resolve_right hne
  exact_mod_cast sub_eq_zero.mp this

lemma order_eq (s : DiscSection) : meromorphicOrderAt s.value 0 = (s.exponent : WithTop ℤ) := by
  have hg : AnalyticAt ℂ (fun z => Complex.exp (s.logUnit z)) 0 := s.analytic.cexp
  have hmero : MeromorphicAt s.value 0 := by
    have := ((MeromorphicAt.id (0 : ℂ)).zpow s.exponent).mul hg.meromorphicAt
    exact this
  rw [meromorphicOrderAt_eq_int_iff hmero]
  refine ⟨_, hg, Complex.exp_ne_zero _, Filter.Eventually.of_forall fun z => ?_⟩
  simp [DiscSection.value]

end OMA.H503647

theorem OMA.solution : type_of% @OMA.S_mo_503647.main := by
  have p1 : ∀ (s : DiscSection) (b : BoundaryLog),
      (∀ t : ℝ, Complex.exp (b.path t) = s.value (circleParam t)) →
      meromorphicOrderAt s.value 0 = (winding b : WithTop ℤ) := by
    intro s b h
    rw [OMA.H503647.winding_eq s b h, OMA.H503647.order_eq]
  refine ⟨p1, fun I F _ ν s b h => ?_⟩
  have hdeg : degree s = obstruction b (curveChain ν) := by
    simp only [degree, curveChain, obstruction, map_sum, FreeAbelianGroup.lift_apply_of]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [p1 (s i) (b (ν i)) (h i)]
    rfl
  refine ⟨hdeg, fun B hB hd k hk hmem => ?_⟩
  have := hB _ hmem
  rw [map_zsmul, ← hdeg, smul_eq_mul] at this
  exact (mul_ne_zero hk hd) this
