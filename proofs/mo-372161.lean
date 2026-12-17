-- Upstream: statements/mo-372161.lean (declaration OMA.S_mo_372161.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_372161
import Mathlib

open OMA.S_mo_372161

namespace OMA.H372161

lemma diag_iff (f : Sections →ₗ[ℂ] ℂ) (u : Sections) :
    u ∈ (diagonal f).ker ↔ ∀ v : Sections,
      (-(diagonal f v).1 ^ 2 - (diagonal f v).2.1 * (diagonal f v).2.2 = 0) →
      -(diagonal f (u + v)).1 ^ 2 - (diagonal f (u + v)).2.1 * (diagonal f (u + v)).2.2 = 0 := by
  have hd : ∀ w, diagonal f w = (f w, 0, 0) := fun w => rfl
  simp only [LinearMap.mem_ker, hd]
  constructor
  · intro h v hv
    have h' : f u = 0 := congrArg Prod.fst h
    rw [map_add, h', zero_add]; exact hv
  · intro h
    have := h 0 (by simp)
    simp only [map_zero, add_zero, mul_zero, sub_zero, neg_eq_zero] at this
    have h' : f u = 0 := pow_eq_zero_iff two_ne_zero |>.mp this
    rw [h']
    rfl

lemma aff_iff (x : ℂ) (hx : x ≠ 0) (u : Sections) :
    u ∈ (affineEval x).ker ↔ ∀ v : Sections,
      (-(affineEval x v).1 ^ 2 - (affineEval x v).2.1 * (affineEval x v).2.2 = 0) →
      -(affineEval x (u + v)).1 ^ 2 -
        (affineEval x (u + v)).2.1 * (affineEval x (u + v)).2.2 = 0 := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h v hv
    rw [map_add, h, zero_add]; exact hv
  · intro h
    set e := affineEval x u with he
    have h0 := h 0 (by simp)
    simp only [add_zero] at h0
    rw [← he] at h0
    have v1 : affineEval x (0, Pi.single 0 1, 0) = (0, 1, 0) := by
      simp [affineEval, diagAt, evalPoly, Fin.sum_univ_three]
    have v2 : affineEval x (0, 0, Pi.single 0 x⁻¹) = (0, 0, 1) := by
      simp [affineEval, diagAt, evalPoly, Fin.sum_univ_three, hx]
    have h1 := h (0, Pi.single 0 1, 0) (by rw [v1]; simp)
    have h2 := h (0, 0, Pi.single 0 x⁻¹) (by rw [v2]; simp)
    rw [map_add, v1, ← he] at h1
    rw [map_add, v2, ← he] at h2
    simp only [Prod.fst_add, Prod.snd_add, add_zero] at h1 h2
    have e3 : e.2.2 = 0 := by linear_combination h0 - h1
    have e2 : e.2.1 = 0 := by linear_combination h0 - h2
    rw [e2, e3] at h0
    have e1 : e.1 = 0 := by
      have : e.1 ^ 2 = 0 := by linear_combination -h0
      exact pow_eq_zero_iff two_ne_zero |>.mp this
    exact Prod.ext e1 (Prod.ext e2 e3)

lemma finrank_sections : Module.finrank ℂ Sections = 10 := by
  simp [Module.finrank_prod]

end OMA.H372161

theorem OMA.solution : type_of% @OMA.S_mo_372161.main := by
  refine ⟨fun x u => ?_, ?_, ?_⟩
  · rcases x with _ | uv
    · exact OMA.H372161.diag_iff _ u
    · by_cases h0 : uv.1.1 = 0
      · simp only [vanishing, hitchinValue, evalFiber, if_pos h0]
        exact OMA.H372161.diag_iff _ u
      · simp only [vanishing, hitchinValue, evalFiber, if_neg h0]
        exact OMA.H372161.aff_iff _ h0 u
  · have hsurj : Function.Surjective (diagAt 0) := fun y =>
      ⟨(Pi.single 0 y, 0, 0), by simp [diagAt, evalPoly, Fin.sum_univ_four]⟩
    have hk : vanishing q = (diagAt 0).ker := by
      simp only [vanishing, evalFiber, q, if_pos rfl, diagonal]
      ext u; simp
    have := LinearMap.finrank_range_add_finrank_ker (diagAt 0)
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, OMA.H372161.finrank_sections] at this
    rw [hk]
    simp at this
    omega
  · have hsurj : Function.Surjective (affineEval 1) := fun y =>
      ⟨(Pi.single 0 y.1, Pi.single 0 y.2.1, Pi.single 0 y.2.2),
        by simp [affineEval, diagAt, evalPoly, Fin.sum_univ_four, Fin.sum_univ_three]⟩
    have hk : vanishing s = (affineEval 1).ker := by
      simp [vanishing, evalFiber, s]
    have := LinearMap.finrank_range_add_finrank_ker (affineEval 1)
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, OMA.H372161.finrank_sections] at this
    rw [hk]
    simp [Module.finrank_prod] at this
    omega
