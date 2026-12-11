-- Upstream: statements/arxiv-2306.07378.lean (declaration OMA.S_arxiv_2306_07378.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_arxiv_2306_07378
import Mathlib

open OMA.S_arxiv_2306_07378

namespace SB230607378

def toM (A : Mat2) : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![A.1, A.2.1], ![A.2.2.1, A.2.2.2]]

lemma toM_mul (A B : Mat2) : toM (matMul A B) = toM A * toM B := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [toM, matMul, Matrix.mul_apply, Fin.sum_univ_two]

lemma toM_add (A B : Mat2) : toM (matAdd A B) = toM A + toM B := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [toM, matAdd]

lemma toM_sub (A B : Mat2) : toM (matSub A B) = toM A - toM B := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [toM, matSub]

lemma toM_smul (s : ℂ) (A : Mat2) : toM (matSmul s A) = s • toM A := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [toM, matSmul]

lemma toM_comm (A B : Mat2) : toM (matComm A B) = toM A * toM B - toM B * toM A := by
  rw [matComm, toM_sub, toM_mul, toM_mul]

lemma toM_inj {A B : Mat2} (h : toM A = toM B) : A = B := by
  have e11 := congrFun (congrFun h 0) 0
  have e12 := congrFun (congrFun h 0) 1
  have e21 := congrFun (congrFun h 1) 0
  have e22 := congrFun (congrFun h 1) 1
  simp [toM] at e11 e12 e21 e22
  exact Prod.ext e11 (Prod.ext e12 (Prod.ext e21 e22))

lemma adj_mul (G : Mat2) (h : matDet G = 1) : toM (matAdj G) * toM G = 1 := by
  rw [← toM_mul]
  simp only [matDet] at h
  ext i j; fin_cases i <;> fin_cases j <;> simp [toM, matMul, matAdj] <;> first | ring1 | linear_combination h | linear_combination -h

end SB230607378

open SB230607378

theorem OMA.solution : type_of% @OMA.S_arxiv_2306_07378.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a β c z hz ha hb hb'
    have d1 : deriv (fun w => (β w)⁻¹) z = -deriv β z / β z ^ 2 := (hb.hasDerivAt.inv hz).deriv
    have d3 : deriv (fun w => (a w - deriv β w / β w) / β w) z = ((deriv a z - (deriv (deriv β) z * β z - deriv β z * deriv β z) / β z ^ 2) * β z - (a z - deriv β z / β z) * deriv β z) / β z ^ 2 :=
      ((ha.hasDerivAt.sub (hb'.hasDerivAt.div hb.hasDerivAt hz)).div hb.hasDerivAt hz).deriv
    have d4 : deriv (fun w => β w) z = deriv β z := rfl
    refine ⟨?_, ?_⟩
    · simp [matDet, operGauge]; field_simp
    · simp only [matDeriv, operGauge]
      rw [d1, d3, d4, deriv_const]
      simp only [matAdd, matMul, matAdj, sl2, operMat, operPotential, Prod.mk.injEq]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring
  · intro G Gz Gt Gzt L Lt M Mz hG Ginv Ltilde Mtilde dGinv_t dGinv_z Ltilde_t Mtilde_z
    apply toM_inj
    have h1 : toM (matAdj G) * toM G = 1 := adj_mul G hG
    have h2 : ∀ X, toM (matAdj G) * (toM G * X) = X := by
      intro X; rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
    simp only [Ltilde_t, Mtilde_z, Ltilde, Mtilde, dGinv_t, dGinv_z, Ginv, toM_add, toM_sub, toM_mul, toM_smul, toM_comm,
      neg_one_smul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_neg, Matrix.neg_mul,
      Matrix.mul_assoc, h1, h2]
    abel
  · intro a b c m₁ m₂ m₃ t ha hb hc hD
    simp only [matDeriv, sl2, matComm, matSub, matMul, Prod.mk.injEq] at hD
    obtain ⟨e1, e2, e3, -⟩ := hD
    have hf : (fun s => -matDet (sl2 (a s) (b s) (c s))) = fun s => a s ^ 2 + b s * c s := by
      funext s; simp [matDet, sl2]; ring
    have hd : deriv (fun s => a s ^ 2 + b s * c s) t = (2 : ℕ) * a t ^ (2 - 1) * deriv a t + (deriv b t * c t + b t * deriv c t) :=
      ((ha.hasDerivAt.pow 2).add (hb.hasDerivAt.mul hc.hasDerivAt)).deriv
    have e1' : deriv a t = _ := e1
    have e2' : deriv b t = _ := e2
    have e3' : deriv c t = _ := e3
    rw [hf, hd, e1', e2', e3']
    push_cast
    ring
  · intro H q p hq af bf cf
    have h1 := ((hasDerivAt_const q H).sub ((hasDerivAt_pow 2 q).mul_const (p ^ 2))).div (hasDerivAt_id q) hq
    have dc1 : deriv (fun x => cf x p) q = _ := h1.deriv
    have h2 := (((hasDerivAt_pow 2 p).const_mul (q ^ 2)).const_sub H).div_const q
    have dc2 : deriv (fun y => cf q y) p = _ := h2.deriv
    simp only [poissonBracket, dc1, dc2]
    simp only [af, bf, cf]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> field_simp <;> ring
  · intro a b c
    simp only [matMul, sl2, matSmul, matDet, matOne, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  · intro α q p t hα hq hp Qf Pf
    have dQ : deriv (fun s => Qf (q s) (p s)) t = -deriv p t / α := by
      have := (hp.hasDerivAt.neg.div_const α)
      exact this.deriv
    have dP : deriv (fun s => Pf (q s) (p s)) t = 2 * p t * deriv p t + α * deriv q t := by
      have h := ((hp.hasDerivAt.pow 2).add (hq.hasDerivAt.const_mul α))
      have e : deriv (fun s => Pf (q s) (p s)) t = _ := h.deriv
      rw [e]; push_cast; ring
    rw [dQ, dP]
    refine ⟨?_, ?_, ?_⟩
    · simp only [poissonBracket, Qf, Pf]
      simp
      field_simp
    · simp [matDet, sl2, Pf]; ring
    · constructor
      · rintro ⟨h1, h2⟩
        rw [h1, h2]
        constructor
        · field_simp
        · ring
      · rintro ⟨h1, h2⟩
        have hp' : deriv p t = -α := by
          field_simp at h1; linear_combination -h1
        refine ⟨?_, hp'⟩
        rw [hp'] at h2
        have : α * (deriv q t - 2 * p t) = 0 := by linear_combination h2
        rcases mul_eq_zero.mp this with h | h
        · exact absurd h hα
        · linear_combination h
