-- Upstream: statements/mo-83863.lean (declaration OMA.S_mo_83863.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_83863
import Mathlib

open OMA.S_mo_83863

namespace SB83863

variable {R : Type*} [CommRing R]

def toM (x : R × R × R × R) : Matrix (Fin 2) (Fin 2) R := !![x.1, x.2.1; x.2.2.1, x.2.2.2]

lemma toM_mul (M N : R × R × R × R) : toM (mat2Mul M N) = toM M * toM N := by
  obtain ⟨a, b, c, d⟩ := M
  obtain ⟨a', b', c', d'⟩ := N
  ext i j <;> fin_cases i <;> fin_cases j <;> simp [toM, mat2Mul, Matrix.mul_apply, Fin.sum_univ_two]

lemma toM_inj {M N : R × R × R × R} (h : toM M = toM N) : M = N := by
  obtain ⟨a, b, c, d⟩ := M
  obtain ⟨a', b', c', d'⟩ := N
  have h1 := congrFun (congrFun h 0) 0
  have h2 := congrFun (congrFun h 0) 1
  have h3 := congrFun (congrFun h 1) 0
  have h4 := congrFun (congrFun h 1) 1
  simp [toM] at h1 h2 h3 h4
  simp [h1, h2, h3, h4]

lemma toM_one : toM ((1, 0, 0, 1) : R × R × R × R) = 1 := by
  ext i j <;> fin_cases i <;> fin_cases j <;> simp [toM]

lemma toM_add (M N : R × R × R × R) :
    toM (M.1 + N.1, M.2.1 + N.2.1, M.2.2.1 + N.2.2.1, M.2.2.2 + N.2.2.2) = toM M + toM N := by
  ext i j <;> fin_cases i <;> fin_cases j <;> simp [toM]

lemma toM_tc (P Q : R × R × R × R) (φ : R → R) (M : R × R × R × R) :
    toM (twistedConj P Q φ M) = toM P * (toM M).map φ * toM Q := by
  simp only [twistedConj, toM_mul]
  congr 2
  ext i j <;> fin_cases i <;> fin_cases j <;> simp [toM]

lemma tc_diag (σ : R → R) (a b c d : R) :
    twistedConj (1, 0, 0, -1) (1, 0, 0, -1) σ (a, b, c, d) = (σ a, -σ b, -σ c, σ d) := by
  simp only [twistedConj, mat2Mul, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

end SB83863

open SB83863 in
theorem OMA.solution : type_of% @OMA.S_mo_83863.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R _ f g
    dsimp only
    refine ⟨fun x y z => ?_, ?_, fun x y => ?_, fun x => ?_, fun x y => ?_, ?_⟩
    · obtain ⟨a0, a1, a2, a3⟩ := x
      obtain ⟨b0, b1, b2, b3⟩ := y
      obtain ⟨c0, c1, c2, c3⟩ := z
      simp only [quatMul, Prod.mk.injEq]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
    · simp only [quatMul, Prod.mk.injEq]
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩,
        ⟨?_, ?_, ?_, ?_⟩⟩ <;> ring
    · obtain ⟨a0, a1, a2, a3⟩ := x
      obtain ⟨b0, b1, b2, b3⟩ := y
      simp only [quatMul, quatConj, Prod.mk.injEq]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
    · obtain ⟨a0, a1, a2, a3⟩ := x
      simp only [quatMul, quatTrace, quatNorm, Prod.mk.injEq]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
    · obtain ⟨a0, a1, a2, a3⟩ := x
      obtain ⟨b0, b1, b2, b3⟩ := y
      simp only [quatMul, quatNorm]
      ring
    · simp only [quatMul, quatTrace]
      ring
  · intro R _ u v g
    simp only [quatMul, quatTrace]
    constructor <;> ring
  · intro R _ f s
    refine ⟨?_, fun x y => ?_, fun x => ?_, fun x => ?_⟩
    · simp only [splitHom, Prod.mk.injEq]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
    · obtain ⟨a0, a1, a2, a3⟩ := x
      obtain ⟨b0, b1, b2, b3⟩ := y
      simp only [quatMul, splitHom, mat2Mul, Prod.mk.injEq]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
    · obtain ⟨a0, a1, a2, a3⟩ := x
      simp only [splitHom, mat2Trace, quatTrace]
      ring
    · obtain ⟨a0, a1, a2, a3⟩ := x
      simp only [splitHom, mat2Det, quatNorm]
      ring
  · refine ⟨?_, ?_⟩
    · intro R _ P Q φ hPQ hQP h1 ha hm
      have h0 : φ 0 = 0 := by
        have h := ha 0 0
        rw [add_zero] at h
        linear_combination -h
      let ψ : R →+* R :=
        { toFun := φ, map_one' := h1, map_mul' := hm, map_zero' := h0, map_add' := ha }
      have hmul : ∀ X Y : Matrix (Fin 2) (Fin 2) R, (X * Y).map φ = X.map φ * Y.map φ :=
        fun X Y => Matrix.map_mul (f := ψ)
      have hadd : ∀ X Y : Matrix (Fin 2) (Fin 2) R, (X + Y).map φ = X.map φ + Y.map φ := by
        intro X Y
        ext i j
        simp [ha]
      have hP : toM Q * toM P = 1 := by rw [← toM_mul, hQP, toM_one]
      have hP' : toM P * toM Q = 1 := by rw [← toM_mul, hPQ, toM_one]
      have key : ∀ M, twistedConj P Q φ M = M → toM P * (toM M).map φ * toM Q = toM M :=
        fun M h => by rw [← toM_tc, h]
      refine ⟨?_, fun M N hM hN => ⟨?_, ?_⟩, fun M hM => ⟨?_, ?_⟩⟩
      · apply toM_inj
        rw [toM_tc, toM_one, Matrix.map_one φ h0 h1, Matrix.mul_one, hP']
      · have eM := key M hM
        have eN := key N hN
        apply toM_inj
        rw [toM_tc, toM_mul, hmul]
        calc toM P * ((toM M).map φ * (toM N).map φ) * toM Q
            = (toM P * (toM M).map φ * toM Q) * (toM P * (toM N).map φ * toM Q) := by
              simp only [Matrix.mul_assoc]
              rw [← Matrix.mul_assoc (toM Q) (toM P), hP, Matrix.one_mul]
          _ = toM M * toM N := by rw [eM, eN]
      · have eM := key M hM
        have eN := key N hN
        apply toM_inj
        rw [toM_tc, toM_add, hadd, Matrix.mul_add, Matrix.add_mul, eM, eN]
      · have eM := key M hM
        have htr : ∀ X : R × R × R × R, mat2Trace X = (toM X).trace := by
          intro X
          simp [mat2Trace, toM, Matrix.trace_fin_two]
        rw [htr]
        conv_rhs => rw [← eM]
        rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hP, Matrix.one_mul]
        simp [Matrix.trace_fin_two, ha]
      · have eM := key M hM
        have hdt : ∀ X : R × R × R × R, mat2Det X = (toM X).det := by
          intro X
          simp [mat2Det, toM, Matrix.det_fin_two]
        have hdet : (toM Q).det * (toM P).det = 1 := by
          rw [← Matrix.det_mul, hP, Matrix.det_one]
        have hd : φ (toM M).det = ((toM M).map φ).det := RingHom.map_det ψ (toM M)
        rw [hdt, hd]
        conv_rhs => rw [← eM]
        rw [Matrix.det_mul, Matrix.det_mul]
        linear_combination (-((toM M).map φ).det) * hdet
    · intro R _ σ h1 ha hm
      have hiff : ∀ M : R × R × R × R,
          twistedConj (1, 0, 0, -1) (1, 0, 0, -1) σ M = M ↔
            σ M.1 = M.1 ∧ σ M.2.1 = -M.2.1 ∧ σ M.2.2.1 = -M.2.2.1 ∧ σ M.2.2.2 = M.2.2.2 := by
        intro M
        obtain ⟨a, b, c, d⟩ := M
        rw [tc_diag]
        simp only [Prod.mk.injEq]
        constructor
        · rintro ⟨e1, e2, e3, e4⟩
          exact ⟨e1, by linear_combination -e2, by linear_combination -e3, e4⟩
        · rintro ⟨e1, e2, e3, e4⟩
          exact ⟨e1, by linear_combination -e2, by linear_combination -e3, e4⟩
      refine ⟨hiff, fun y f hy hf => ⟨fun x w z => ?_, fun x w => ?_⟩⟩
      · obtain ⟨a0, a1, a2, a3⟩ := x
        obtain ⟨b0, b1, b2, b3⟩ := w
        obtain ⟨c0, c1, c2, c3⟩ := z
        simp only [ramOrderMul, Prod.mk.injEq]
        refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
      · subst hf
        dsimp only
        obtain ⟨a0, a1, a2, a3⟩ := x
        obtain ⟨b0, b1, b2, b3⟩ := w
        refine ⟨?_, ?_, fun e1 e2 e3 e4 => ?_⟩
        · simp only [ramOrderMul, mat2Mul, Prod.mk.injEq]
          refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
        · simp only [mat2Det]
          ring
        · refine (hiff _).2 ⟨?_, ?_, ?_, ?_⟩
          · exact e1
          · simp only [hm, hy, e2]
            ring
          · simp only [hm, hy, e3]
            ring
          · exact e4
