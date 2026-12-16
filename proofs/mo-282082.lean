-- Upstream: statements/mo-282082.lean (declaration OMA.S_mo_282082.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_282082
import Mathlib

open OMA.S_mo_282082

namespace OMA.Aux_mo_282082

def MX : Mat := !![0, 1; 1, 0]
def MZ : Mat := !![1, 0; 0, -1]

def G (ab : Bool × Bool) : Mat :=
  (if ab.1 then MX else 1) * (if ab.2 then MZ else 1)

def F (g : LorentzPlane) : Mat := G g.2

end OMA.Aux_mo_282082

open OMA.Aux_mo_282082 in
theorem OMA.solution : type_of% @OMA.S_mo_282082.main := by
  refine ⟨F, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact continuous_of_discreteTopology.comp continuous_snd
  · rintro ⟨t, a, b⟩
    cases a <;> cases b <;> simp [F, G, MX, MZ, Matrix.det_fin_two, Matrix.mul_fin_two,
      Matrix.one_fin_two]
  · simp [F, G]
  · rintro ⟨t, a, b⟩ ⟨s, a', b'⟩
    refine ⟨if (b && a') then -1 else 1, ?_⟩
    cases a <;> cases b <;> cases a' <;> cases b' <;>
      ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [F, G, MX, MZ, lorentzMul, Matrix.mul_fin_two, Matrix.one_fin_two]
  · intro t; simp [F, G]
  · intro W hW
    by_cases hbot : W = ⊥
    · exact Or.inl hbot
    right
    obtain ⟨v, hvW, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    have hZ : ∀ w ∈ W, (![w 0, -w 1] : Vec) ∈ W := by
      intro w hw
      have h := hW (0, false, true) w hw
      convert h using 1
      ext i; fin_cases i <;> simp [F, G, MZ, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hX : ∀ w ∈ W, (![w 1, w 0] : Vec) ∈ W := by
      intro w hw
      have h := hW (0, true, false) w hw
      convert h using 1
      ext i; fin_cases i <;> simp [F, G, MX, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hall : (![1, 0] : Vec) ∈ W ∧ (![0, 1] : Vec) ∈ W := by
      by_cases h0 : v 0 = 0
      · have h1 : v 1 ≠ 0 := by
          intro h1; apply hv0; ext i; fin_cases i <;> simp [h0, h1]
        have hm : (![0, 1] : Vec) ∈ W := by
          have := W.smul_mem ((2 * v 1)⁻¹) (W.sub_mem hvW (hZ v hvW))
          convert this using 1
          ext i; fin_cases i <;> simp [h0, Matrix.vecHead, Matrix.vecTail] <;> field_simp <;> ring
        refine ⟨?_, hm⟩
        have := hX _ hm
        simpa using this
      · have hm : (![1, 0] : Vec) ∈ W := by
          have := W.smul_mem ((2 * v 0)⁻¹) (W.add_mem hvW (hZ v hvW))
          convert this using 1
          ext i; fin_cases i <;> simp [Matrix.vecHead, Matrix.vecTail] <;> field_simp <;> ring
        refine ⟨hm, ?_⟩
        have := hX _ hm
        simpa using this
    rw [eq_top_iff]
    intro u _
    have hu : u = u 0 • (![1, 0] : Vec) + u 1 • (![0, 1] : Vec) := by
      ext i; fin_cases i <;> simp
    rw [hu]
    exact W.add_mem (W.smul_mem _ hall.1) (W.smul_mem _ hall.2)
  · rintro ⟨c, hc⟩
    have h1 := hc (0, true, false) (0, false, true)
    have h2 := hc (0, false, true) (0, true, false)
    have e1 : lorentzMul (0, true, false) (0, false, true) = (0, true, true) := by
      simp [lorentzMul]
    have e2 : lorentzMul (0, false, true) (0, true, false) = (0, true, true) := by
      simp [lorentzMul]
    rw [e1] at h1
    rw [e2] at h2
    have h3 := congrFun (congrFun (h1.trans h2.symm) 0) 1
    have h4 : -((c (0, true, false) : ℂ) * c (0, false, true)) =
        (c (0, false, true) : ℂ) * c (0, true, false) := by
      simpa [F, G, MX, MZ, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul] using h3
    have hx := (c (0, true, false)).ne_zero
    have hz := (c (0, false, true)).ne_zero
    have : (c (0, true, false) : ℂ) * c (0, false, true) = 0 := by
      linear_combination (-1 / 2 : ℂ) * h4
    exact mul_ne_zero hx hz this
