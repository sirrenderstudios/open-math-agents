-- Upstream: statements/mo-184333.lean (declaration OMA.S_mo_184333.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_184333
import Mathlib

open OMA.S_mo_184333
open SchwartzMap MeasureTheory
open scoped SchwartzMap InnerProductSpace

namespace OMA.S_mo_184333.Aux

theorem ccr (i j : Fin 3) (g : Pauli) :
    position i (momentum j g) - momentum j (position i g) = if i = j then g else 0 := by
  have ht : (fun x => (coord i) x).HasTemperateGrowth := (coord i).hasTemperateGrowth
  have hfun : ⇑(SchwartzMap.smulLeftCLM Spin (coord i) g) = (⇑(coord i) • ⇑g) := by
    rw [SchwartzMap.smulLeftCLM_apply ht]; rfl
  ext x : 1
  simp only [position, momentum, SchwartzMap.sub_apply, LinearMap.neg_apply,
    ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_comp', Function.comp_apply,
    SchwartzMap.neg_apply, SchwartzMap.evalCLM_apply_apply, SchwartzMap.fderivCLM_apply,
    SchwartzMap.smulLeftCLM_apply_apply ht]
  rw [hfun, fderiv_smul (coord i).differentiableAt (g.differentiableAt),
    ContinuousLinearMap.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply]
  have hc : (coord i) (Pi.single j (1 : ℝ)) = if i = j then 1 else 0 := by
    simp only [coord, ContinuousLinearMap.coe_comp', Function.comp_apply,
      ContinuousLinearMap.proj_apply, Complex.ofRealCLM_apply, Pi.single_apply]
    split_ifs <;> simp
  rw [hc]
  split_ifs with h
  · simp [smul_neg]
  · simp [smul_neg]

end OMA.S_mo_184333.Aux

theorem OMA.solution : type_of% @OMA.S_mo_184333.main := by
  intro V _ _ C A Ω hΩ hA hcomm T
  have hT : ∀ g, T g = C (g, 0) Ω := fun g => rfl
  have K : ∀ f g : Pauli, A (f, 0) (T g) = ⟪L f, L g⟫_ℂ • Ω := by
    intro f g
    have h := hcomm (f, 0) (g, 0) Ω
    rw [hA, map_zero, add_zero] at h
    rw [hT, h]
    simp [OMA.S_mo_184333.pairing]
  have Z : ∀ h : Pauli, (∀ f, A (f, 0) (T h) = 0) → h = 0 := by
    intro h hh
    have := hh h
    rw [K, smul_eq_zero] at this
    rcases this with h1 | h1
    · rw [inner_self_eq_zero] at h1
      have h2 : L h = L 0 := by rw [h1, map_zero]
      exact SchwartzMap.injective_toLp 2 volume h2
    · exact absurd h1 hΩ
  have hinj : Function.Injective T := by
    intro g1 g2 h
    have := Z (g1 - g2) (fun f => by rw [map_sub, h, sub_self, map_zero])
    exact sub_eq_zero.mp this
  have R : ∀ (B : Module.End ℂ Pauli) (D : Module.End ℂ (LinearMap.range T)),
      represents A Ω T B D → ∀ g, D (T.rangeRestrict g) = T.rangeRestrict (B g) := by
    intro B D hD g
    apply Subtype.ext
    obtain ⟨h, hh⟩ := LinearMap.mem_range.mp (D (T.rangeRestrict g)).2
    have : h = B g := by
      have := Z (h - B g) (fun f => by rw [map_sub, map_sub, hh, hD f g, K, sub_self])
      exact sub_eq_zero.mp this
    rw [← hh, this]
    rfl
  refine ⟨hinj, ?_, ?_⟩
  · intro B
    let E := LinearEquiv.ofInjective T hinj
    have hE : ∀ g, E g = T.rangeRestrict g := fun g => Subtype.ext rfl
    let D : Module.End ℂ (LinearMap.range T) := E.toLinearMap ∘ₗ B ∘ₗ E.symm.toLinearMap
    have hD : represents A Ω T B D := by
      intro f g
      have : E.symm (T.rangeRestrict g) = g := by
        rw [← hE, LinearEquiv.symm_apply_apply]
      simp only [D, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, this]
      rw [hE]
      exact K f (B g)
    refine ⟨D, hD, fun D' hD' => ?_⟩
    apply LinearMap.ext
    intro w
    obtain ⟨g, rfl⟩ := T.surjective_rangeRestrict w
    rw [R B D' hD', R B D hD]
  · intro i j X P hX hP v
    obtain ⟨g, rfl⟩ := T.surjective_rangeRestrict v
    rw [R _ P hP, R _ X hX, R _ X hX, R _ P hP, ← map_sub,
      OMA.S_mo_184333.Aux.ccr]
    split_ifs <;> simp
