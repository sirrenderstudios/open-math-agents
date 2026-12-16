-- Upstream: statements/mo-282082.lean (declaration OMA.S_mo_282082.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_282082
import Mathlib

open OMA.S_mo_282082

theorem OMA.solution : type_of% @OMA.S_mo_282082.main := by
  let X : Mat := !![0, 1; 1, 0]
  let Z : Mat := !![1, 0; 0, -1]
  let G : Bool × Bool → Mat := fun b => (if b.1 then X else 1) * (if b.2 then Z else 1)
  refine ⟨fun g => G g.2, (continuous_of_discreteTopology (f := G)).comp continuous_snd, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨t, a, b⟩
    cases a <;> cases b <;> simp [G, X, Z, Matrix.det_fin_two]
  · simp [G]
  · rintro ⟨t, a, b⟩ ⟨s, a', b'⟩
    refine ⟨if b && a' then -1 else 1, ?_⟩
    cases a <;> cases b <;> cases a' <;> cases b' <;>
      (ext i j; fin_cases i <;> fin_cases j <;>
        simp [G, X, Z, lorentzMul, Matrix.mul_apply, Fin.sum_univ_two])
  · intro t; simp [G]
  · intro W hW
    have hZ : ∀ v, v ∈ W → Z.mulVec v ∈ W := fun v hv => by
      simpa [G] using hW (0, false, true) v hv
    have hX : ∀ v, v ∈ W → X.mulVec v ∈ W := fun v hv => by
      simpa [G] using hW (0, true, false) v hv
    by_cases hb : W = ⊥
    · exact Or.inl hb
    right
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff W).1 hb
    have hXe0 : X.mulVec (Pi.single 0 1) = Pi.single 1 1 := by
      ext i; fin_cases i <;> simp [X, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hXe1 : X.mulVec (Pi.single 1 1) = Pi.single 0 1 := by
      ext i; fin_cases i <;> simp [X, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hboth : (Pi.single 0 1 : Vec) ∈ W ∧ (Pi.single 1 1 : Vec) ∈ W := by
      by_cases h0 : v 0 = 0
      · have h1 : v 1 ≠ 0 := by
          intro h1; apply hv0; ext i; fin_cases i <;> simp [h0, h1]
        have he1 : (Pi.single 1 1 : Vec) = (2 * v 1)⁻¹ • (v - Z.mulVec v) := by
          ext i; fin_cases i <;> simp [Z, Matrix.vecHead, Matrix.vecTail, dotProduct, Fin.sum_univ_two, h0] <;>
            (try field_simp) <;> (try ring)
        have m1 : (Pi.single 1 1 : Vec) ∈ W := by
          rw [he1]; exact W.smul_mem _ (W.sub_mem hv (hZ v hv))
        exact ⟨hXe1 ▸ hX _ m1, m1⟩
      · have he0 : (Pi.single 0 1 : Vec) = (2 * v 0)⁻¹ • (v + Z.mulVec v) := by
          ext i; fin_cases i <;> simp [Z, Matrix.vecHead, Matrix.vecTail, dotProduct, Fin.sum_univ_two, h0] <;>
            (try field_simp) <;> (try ring)
        have m0 : (Pi.single 0 1 : Vec) ∈ W := by
          rw [he0]; exact W.smul_mem _ (W.add_mem hv (hZ v hv))
        exact ⟨m0, hXe0 ▸ hX _ m0⟩
    rw [Submodule.eq_top_iff']
    intro x
    have hx : x = x 0 • (Pi.single 0 1 : Vec) + x 1 • (Pi.single 1 1 : Vec) := by
      ext i; fin_cases i <;> simp
    rw [hx]
    exact W.add_mem (W.smul_mem _ hboth.1) (W.smul_mem _ hboth.2)
  · rintro ⟨c, hc⟩
    have e1 := congrFun (congrFun (hc (0, true, false) (0, false, true)) 0) 1
    have e2 := congrFun (congrFun (hc (0, false, true) (0, true, false)) 0) 1
    simp [G, X, Z, lorentzMul, Matrix.mul_apply, Fin.sum_univ_two] at e1 e2
    apply (c (0, true, true)).ne_zero
    linear_combination (e2 - e1) / 2
