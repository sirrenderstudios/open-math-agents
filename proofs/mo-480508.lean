-- Upstream: statements/mo-480508.lean (declaration OMA.S_mo_480508.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_480508
import Mathlib

open OMA.S_mo_480508
open Matrix
open scoped Kronecker

namespace OMA.S_mo_480508.Aux

theorem sum_inv {F : Type} [Field F] {n : ℕ} (u : (Matrix (Fin n) (Fin n) F)ˣ) (i j : Fin n) :
    ∑ k, (u⁻¹).val k i * u.val j k = if j = i then 1 else 0 := by
  have h : (u.val * (u⁻¹).val) j i = (1 : Matrix (Fin n) (Fin n) F) j i := by
    rw [Units.mul_inv]
  rw [Matrix.mul_apply] at h
  rw [Matrix.one_apply] at h
  rw [← h]
  exact Finset.sum_congr rfl (fun k _ => mul_comm _ _)

theorem det_adj {F : Type} [Field F] {n : ℕ} (u : (Matrix (Fin n) (Fin n) F)ˣ) :
    (adjoint u).det = 1 := by
  unfold adjoint
  rw [det_kronecker, det_transpose, ← mul_pow, ← det_mul, Units.inv_mul, det_one, one_pow]

end OMA.S_mo_480508.Aux

theorem OMA.solution : type_of% @OMA.S_mo_480508.main := by
  intro X K L _ _ ι O hO0 hO1 deg hdeg n hn g
  constructor
  · intro hs
    by_contra hne
    have hn2 : 2 ≤ n := by omega
    let p0 : Fin n × Fin n := (⟨0, hn⟩, ⟨0, hn⟩)
    let Bm : Matrix (Fin n × Fin n) (Fin 1) K := fun p _ => if p.1 = p.2 then 1 else 0
    have h := hs 1 one_pos (by simp [Fintype.card_prod]; nlinarith) Bm (fun _ => 1) (fun x =>
      ⟨Matrix.of fun p _ => if p.1 = p.2 then (1 : L x) else 0,
       Matrix.of fun _ p => if p = p0 then (1 : L x) else 0, ?_, ?_, ?_, ?_⟩)
    · have hd : (fun x => (adjoint (g x)).det) = fun _ => 1 := by
        funext x; exact OMA.S_mo_480508.Aux.det_adj (g x)
      simp only [Units.val_one, det_one, hd, hdeg] at h
      simp at h
    · intro i j; rw [Matrix.of_apply]; split_ifs
      · exact hO1 x
      · exact hO0 x
    · intro i j; rw [Matrix.of_apply]; split_ifs
      · exact hO1 x
      · exact hO0 x
    · ext i j
      rw [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j, Matrix.mul_apply,
        Finset.sum_eq_single p0]
      · simp [p0]
      · intro b _ hb; simp [hb]
      · simp
    · ext ⟨i, j⟩ c
      rw [Units.val_one, Matrix.mul_one, Matrix.map_apply]
      simp only [adjoint, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
        Matrix.transpose_apply, Units.val_one, Matrix.mul_one, Matrix.map_apply, Bm, Matrix.of_apply]
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rw [OMA.S_mo_480508.Aux.sum_inv (g x) i j]
      split_ifs with h1 h2 h2 <;> simp_all
  · rintro rfl
    intro r hr hr2
    simp at hr2
    omega
