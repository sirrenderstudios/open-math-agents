-- Upstream: statements/mo-398196.lean (declaration OMA.S_mo_398196.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_398196
import Mathlib

open OMA.S_mo_398196 ContinuousLinearMap

theorem OMA.solution : type_of% @OMA.S_mo_398196.main := by
  let p1 : Arrow →L[ℝ] ℝ := (fst ℝ ℝ (ℝ × ℝ)).comp (fst ℝ Base Base)
  let p2 : Arrow →L[ℝ] ℝ := (fst ℝ ℝ ℝ).comp ((snd ℝ ℝ (ℝ × ℝ)).comp (fst ℝ Base Base))
  let q1 : Arrow →L[ℝ] ℝ := (fst ℝ ℝ (ℝ × ℝ)).comp (snd ℝ Base Base)
  let q2 : Arrow →L[ℝ] ℝ := (fst ℝ ℝ ℝ).comp ((snd ℝ ℝ (ℝ × ℝ)).comp (snd ℝ Base Base))
  let B : Arrow →L[ℝ] (Arrow →L[ℝ] ℝ) := p1.smulRight p2 - q1.smulRight q2
  have hB : ∀ u w : Arrow, B u w = u.1.1 * w.1.2.1 - u.2.1 * w.2.2.1 := by
    intro u w
    simp [B, p1, p2, q1, q2]
  let f : Arrow →L[ℝ] (Arrow [⋀^Fin 1]→L[ℝ] ℝ) :=
    (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := Arrow) (F := ℝ) (ι := Fin 1)
      0).toContinuousLinearEquiv.toContinuousLinearMap.comp B
  let C : Arrow [⋀^Fin 2]→L[ℝ] ℝ := ContinuousAlternatingMap.alternatizeUncurryFin f
  have hC : ∀ v : Fin 2 → Arrow, C v = B (v 0) (v 1) - B (v 1) (v 0) := by
    intro v
    simp [C, f, ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_two,
      Fin.removeNth]
    rfl
  refine ⟨fun _ => C, contDiff_const, ?_, ?_, ?_, ?_, ?_⟩
  · intro p
    rw [extDeriv, fderiv_fun_const, Pi.zero_apply]
    exact map_zero (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ Arrow ℝ)
  · intro x y z v
    simp only [hC, hB]
    ring
  · intro x a
    simp only [InKernel, hC, hB, Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor
    · intro h w
      have h1 := h w
      have h2 := h (w.2, 0)
      simp at h1 h2 ⊢
      linarith
    · intro h w
      have h1 := h (w.1, 0)
      simp at h1 ⊢
      linarith
  · refine ⟨(0, 0), ![((1, 0, 0), 0), ((0, 1, 0), 0)], ?_⟩
    simp [hC, hB]
  · refine ⟨(0, 0), ((0, 0, 1), 0), by simp, ?_⟩
    intro w
    simp [hC, hB]
