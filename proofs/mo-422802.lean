-- Upstream: statements/mo-422802.lean (declaration OMA.S_mo_422802.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_422802
import Mathlib

open OMA.S_mo_422802

theorem OMA.solution : type_of% @OMA.S_mo_422802.main := by
  intro d A χ hA hχ μ ν x
  have hd1 : Differentiable ℝ (fderiv ℝ χ) :=
    (hχ.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hsym : IsSymmSndFDerivAt ℝ χ x := hχ.contDiffAt.isSymmSndFDerivAt (by simp)
  have key : ∀ i j, partialD j (partialD i χ) x =
      fderiv ℝ (fderiv ℝ χ) x (Pi.single j 1) (Pi.single i 1) := by
    intro i j
    unfold partialD
    rw [fderiv_clm_apply (hd1 x) (differentiableAt_const _)]
    simp
  have hDi : ∀ i, DifferentiableAt ℝ (partialD i χ) x := fun i => by
    unfold partialD
    exact (hd1 x).clm_apply (differentiableAt_const _)
  have hAd : ∀ i, DifferentiableAt ℝ (A i) x := fun i => (hA i).differentiable (by norm_num) x
  have add : ∀ i j, partialD j (gaugeTransform A χ i) x =
      partialD j (A i) x + partialD j (partialD i χ) x := by
    intro i j
    show fderiv ℝ (fun y => A i y + partialD i χ y) x (Pi.single j 1) = _
    rw [fderiv_fun_add (hAd i) (hDi i)]
    rfl
  constructor
  · unfold fieldStrength
    rw [add, add, key, key, hsym (Pi.single μ 1) (Pi.single ν 1)]
    ring
  · unfold fieldStrength
    ring
