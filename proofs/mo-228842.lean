-- Upstream: statements/mo-228842.lean (declaration OMA.S_mo_228842.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_228842
import Mathlib

open OMA.S_mo_228842

namespace OMA.H_mo_228842

lemma sheet_addS {n : ℕ} (u v r : ℝ) :
    (sheet u v : Coord n) + r • axis alongS = sheet (r + u) v := by
  funext i
  rcases i with (_ | _) | k <;>
    simp [sheet, axis, alongS, alongT]
  ring

lemma sheet_addT {n : ℕ} (u v r : ℝ) :
    (sheet u v : Coord n) + r • axis alongT = sheet u (r + v) := by
  funext i
  rcases i with (_ | _) | k <;>
    simp [sheet, axis, alongS, alongT]
  ring

lemma sheet_S {n : ℕ} (u v : ℝ) : (sheet u v : Coord n) alongS = u := by
  simp [sheet, axis, alongS, alongT]

lemma dS {n : ℕ} (f : Coord n → ℝ) (u v : ℝ) :
    coordDeriv alongS f (sheet u v) = deriv (fun r => f (sheet r v)) u := by
  unfold coordDeriv
  simp only [sheet_addS]
  rw [deriv_comp_add_const (f := fun r => f (sheet r v)), zero_add]

lemma dT {n : ℕ} (f : Coord n → ℝ) (u v : ℝ) :
    coordDeriv alongT f (sheet u v) = deriv (fun r => f (sheet u r)) v := by
  unfold coordDeriv
  simp only [sheet_addT]
  rw [deriv_comp_add_const (f := fun r => f (sheet u r)), zero_add]

lemma ST_ne {n : ℕ} : (alongS : Index n) ≠ alongT := by
  simp [alongS, alongT]

lemma key {n : ℕ} (g : MetricCoeffs n) (w : ℝ → ℝ) (s t : ℝ)
    (hg : ∀ i j u v, g i j (sheet u v) = if i = j then diagonal (w u) i else 0)
    (hSS : ∀ k : Fin n, christoffel g (sheet s t) alongS alongS (.inr k) = 0) :
    sectional g (sheet s t) (w s) =
      (-deriv (deriv w) s / 2 + (w s)⁻¹ * (deriv w s / 2) ^ 2 +
        ∑ k : Fin n, (christoffel g (sheet s t) alongS alongT (.inr k)) ^ 2) / w s := by
  have hST : ∀ u v, g alongS alongT (sheet u v) = 0 := fun u v => by
    rw [hg]; simp [ST_ne]
  have hTS : ∀ u v, g alongT alongS (sheet u v) = 0 := fun u v => by
    rw [hg]; simp [ST_ne.symm]
  have hSSg : ∀ u v, g alongS alongS (sheet u v) = 1 := fun u v => by
    rw [hg]; simp [diagonal, ST_ne]
  have hTT : ∀ u v, g alongT alongT (sheet u v) = w u := fun u v => by
    rw [hg]; simp [diagonal]
  -- first derivatives on the sheet
  have d1 : ∀ u v, coordDeriv alongS (g alongS alongT) (sheet u v) = 0 := fun u v => by
    rw [dS]; simp [hST]
  have d2 : ∀ u v, coordDeriv alongT (g alongS alongT) (sheet u v) = 0 := fun u v => by
    rw [dT]; simp [hST]
  have d3 : ∀ u v, coordDeriv alongS (g alongT alongS) (sheet u v) = 0 := fun u v => by
    rw [dS]; simp [hTS]
  have d4 : ∀ u v, coordDeriv alongT (g alongT alongS) (sheet u v) = 0 := fun u v => by
    rw [dT]; simp [hTS]
  have d5 : ∀ u v, coordDeriv alongS (g alongS alongS) (sheet u v) = 0 := fun u v => by
    rw [dS]; simp [hSSg]
  have d6 : ∀ u v, coordDeriv alongT (g alongS alongS) (sheet u v) = 0 := fun u v => by
    rw [dT]; simp [hSSg]
  have d7 : ∀ u v, coordDeriv alongS (g alongT alongT) (sheet u v) = deriv w u :=
    fun u v => by rw [dS]; simp [hTT]
  have e1 : coordDeriv alongS (coordDeriv alongT (g alongS alongT)) (sheet s t) = 0 := by
    rw [dS]; simp [d2]
  have e2 : coordDeriv alongS (coordDeriv alongS (g alongT alongT)) (sheet s t) =
      deriv (deriv w) s := by
    rw [dS]; simp only [d7]
  have e3 : coordDeriv alongT (coordDeriv alongT (g alongS alongS)) (sheet s t) = 0 := by
    rw [dT]; simp [d6]
  have c1 : christoffel g (sheet s t) alongS alongS alongS = 0 := by
    simp [christoffel, d5]
  have c2 : christoffel g (sheet s t) alongS alongS alongT = 0 := by
    simp [christoffel, d1, d6]
  have c3 : christoffel g (sheet s t) alongS alongT alongS = 0 := by
    simp [christoffel, d3, d6, d1]
  have c4 : christoffel g (sheet s t) alongS alongT alongT = deriv w s / 2 := by
    simp [christoffel, d7, d2]
  have hsum : ∀ (F : Index n → ℝ), ∑ k, F k = F alongS + F alongT + ∑ k : Fin n, F (.inr k) :=
    fun F => by
      rw [Fintype.sum_sum_type, Fintype.sum_bool]
      simp [alongS, alongT, add_comm]
  unfold sectional
  rw [hsum, e1, e2, e3, c1, c2, c3, c4]
  simp only [hSS]
  simp [diagonal, alongT, neg_div, add_assoc]

end OMA.H_mo_228842

open OMA.H_mo_228842

theorem OMA.solution : type_of% @OMA.S_mo_228842.main := by
  intro n g w a b s t _ _ _ hws _ _ _ hg hSS
  have hint : ∀ i j u v, intrinsic w i j (sheet u v) =
      if i = j then diagonal (w u) i else 0 := by
    intro i j u v
    simp only [intrinsic, sheet_S]
  have hG : gaussian w s t = (-deriv (deriv w) s / 2 + (w s)⁻¹ * (deriv w s / 2) ^ 2) / w s := by
    unfold gaussian
    rw [key (intrinsic w) w s t hint (fun k => k.elim0)]
    simp
  have hK := key g w s t hg (fun k => hSS (.inr k))
  have hne : w s ≠ 0 := hws.ne'
  have hM : 0 ≤ mixedNormSq g (sheet s t) := by
    unfold mixedNormSq
    exact Finset.sum_nonneg (fun k _ => sq_nonneg _)
  refine ⟨?_, ?_, ?_⟩
  · rw [hG]
    field_simp
    ring
  · rw [hG, hK, mixedNormSq]
    field_simp
    ring
  · have h2 : gaussian w s t = sectional g (sheet s t) (w s) -
        mixedNormSq g (sheet s t) / w s := by
      rw [hG, hK, mixedNormSq]
      field_simp
      ring
    rw [h2]
    have : 0 ≤ mixedNormSq g (sheet s t) / w s := div_nonneg hM hws.le
    linarith
