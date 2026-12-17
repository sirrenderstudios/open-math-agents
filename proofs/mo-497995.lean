-- Upstream: statements/mo-497995.lean (declaration OMA.S_mo_497995.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_497995
import Mathlib

namespace OMA.S_mo_497995.Aux

open OMA.S_mo_497995

abbrev E1 := Model 1

noncomputable def p0 : E1 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)

noncomputable def g0 : Metric (torus 1) := fun _ => p0.smulRight p0

noncomputable def vol0 : Form (torus 1) 1 :=
  fun _ => ContinuousAlternatingMap.ofSubsingleton ℝ E1 ℝ (0 : Fin 1) p0

theorem closed_zero (p : ℕ) : OMA.S_mo_497995.IsClosed (A := torus 1) (0 : Form (torus 1) p) := by
  have hp : ∀ c, pull (torus 1) (0 : Form (torus 1) p) c = fun _ => 0 := by
    intro c; funext x; ext v; simp [pull]
  refine ⟨fun c => ?_, fun c x _ => ?_⟩
  · rw [hp]; exact contDiffOn_const
  · rw [hp]; ext v; simp [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]

end OMA.S_mo_497995.Aux

open OMA.S_mo_497995 OMA.S_mo_497995.Aux in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_497995.main) := by
  intro h
  have H := h 0 Presentation.standardTorus
  change Claim (torus 1) at H
  have hT : HasTorusCohomology (torus 1) :=
    ⟨fun p => Equiv.refl _, fun _ _ _ _ => Iff.rfl, fun _ _ _ _ _ => Iff.rfl, fun _ => Iff.rfl⟩
  have hg : IsRiemannian g0 := by
    refine ⟨fun x u v => ?_, fun x v hv => ?_, fun c i j => (contDiffOn_const (c := p0 (EuclideanSpace.basisFun (Fin 1) ℝ i) * p0 (EuclideanSpace.basisFun (Fin 1) ℝ j))).congr (fun x _ => rfl)⟩
    · simp [g0, mul_comm]
    · show 0 < p0 v * p0 v
      have : p0 v ≠ 0 := by
        intro h0
        apply hv
        ext i
        fin_cases i
        simpa [p0] using h0
      exact mul_self_pos.mpr this
  have hvol : IsMetricVolume g0 vol0 := by
    refine ⟨fun c => (contDiffOn_const (c := (ContinuousAlternatingMap.ofSubsingleton ℝ E1 ℝ (0 : Fin 1) p0).compContinuousLinearMap (ContinuousLinearMap.id ℝ E1))).congr (fun x _ => rfl), fun x hx => ?_, fun x v => ?_⟩
    · have := congrArg (fun f => f (fun _ => EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) hx
      simp [vol0, p0] at this
    · rw [Matrix.det_unique]
      simp [vol0, g0, sq]
  have hd : IsHodgeDual g0 vol0 (0 : Form (torus 1) 1) (0 : Form (torus 1) 0) := by
    intro x
    refine ⟨0, fun v => by simp [g0], fun v => by simp [vol0]⟩
  obtain ⟨beta, hb⟩ := H hT g0 vol0 0 0 hg hvol hd (closed_zero 1) (closed_zero 0)
  have := hb (fun _ => 0) Fin.elim0
  change (0 : Model 1 [⋀^Fin 0]→L[ℝ] ℝ) Fin.elim0 = _ at this
  simp at this
