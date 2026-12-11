-- Upstream: statements/mo-414239.lean (declaration OMA.S_mo_414239.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_414239
import Mathlib

open OMA.S_mo_414239

namespace SB414239

lemma mm_assoc (A B C : Mat2) : matMul (matMul A B) C = matMul A (matMul B C) := by
  cases A; cases B; cases C; simp only [matMul, Mat2.mk.injEq]
  refine ⟨by ring, by ring, by ring, by ring⟩

lemma id_mm (A : Mat2) : matMul matId A = A := by
  cases A; simp [matMul, matId]

lemma ev_app : ∀ u v : SL2Word, evalWord (u ++ v) = matMul (evalWord u) (evalWord v)
  | [], v => by simp [evalWord, id_mm]
  | g :: u, v => by simp only [List.cons_append, evalWord, ev_app u v, mm_assoc]

lemma ab_app : ∀ u v : SL2Word, abelWord (u ++ v) = abelWord u + abelWord v
  | [], v => by simp [abelWord]
  | g :: u, v => by simp only [List.cons_append, abelWord, ab_app u v]; ring

lemma ab_inv : ∀ u : SL2Word, abelWord u + abelWord (invWord u) = 12 * u.length
  | [] => by simp [abelWord, invWord]
  | g :: u => by
    have := ab_inv u
    simp only [invWord, ab_app, abelWord, List.length_cons]
    cases g <;> simp [abelGen, invGen] <;> push_cast <;> omega

lemma tr_conj (P M₁ M₂ : Mat2) (hP : IsSL2 P) (h : matMul P M₁ = matMul M₂ P) :
    matTrace M₁ = matTrace M₂ := by
  obtain ⟨p, q, r, s⟩ := P
  obtain ⟨a, b, c, d⟩ := M₁
  obtain ⟨a', b', c', d'⟩ := M₂
  simp only [matMul, Mat2.mk.injEq] at h
  obtain ⟨e1, e2, e3, e4⟩ := h
  simp only [IsSL2, matDet] at hP
  simp only [matTrace]
  linear_combination s * e1 - q * e3 - r * e2 + p * e4 - (a + d - a' - d') * hP

lemma ev_rel {w₁ w₂ : SL2Word} (h : SL2Rel w₁ w₂) : evalWord w₁ = evalWord w₂ := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | append _ _ ih1 ih2 => rw [ev_app, ev_app, ih1, ih2]
  | _ => decide

lemma ab_rel {w₁ w₂ : SL2Word} (h : SL2Rel w₁ w₂) : abelWord w₁ % 12 = abelWord w₂ % 12 := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | append _ _ ih1 ih2 => rw [ab_app, ab_app]; omega
  | _ => decide

lemma ev_T : ∀ n : Nat, evalWord (List.replicate n SL2Gen.T) = ⟨1, (n : Int), 0, 1⟩
  | 0 => rfl
  | n + 1 => by
    rw [List.replicate_succ, evalWord, ev_T n]
    simp only [evalGen, matT, matMul]
    congr 1 <;> first | rfl | (push_cast; ring)

lemma ab_T : ∀ n : Nat, abelWord (List.replicate n SL2Gen.T) = n
  | 0 => rfl
  | n + 1 => by rw [List.replicate_succ, abelWord, ab_T n]; simp [abelGen]; ring

lemma kw (F : KodairaFiber) : evalWord (kodairaWord F) = kodairaMonodromy F ∧
    (kodairaEuler F : Int) % 12 = (abelWord (kodairaWord F)) % 12 := by
  rcases F with f | n | n
  · cases f <;> decide
  · simp only [kodairaWord, kodairaMonodromy, kodairaEuler, ev_T, ab_T]
    refine ⟨?_, ?_⟩ <;> first | rfl | trivial | simp
  · simp only [kodairaWord, kodairaMonodromy, kodairaEuler, ev_app, ab_app, ev_T, ab_T]
    refine ⟨?_, ?_⟩
    · simp only [evalWord, evalGen, matS, matId, matMul, Mat2.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
    · simp only [abelWord, abelGen]; push_cast; omega

lemma fsum : ∀ fs : List KodairaFiber,
    ((listNatSum (fs.map kodairaEuler) : Nat) : Int) % 12 = abelWord (fs.flatMap kodairaWord) % 12
  | [] => rfl
  | f :: fs => by
    have h1 := fsum fs
    have h2 := (kw f).2
    simp only [List.map_cons, listNatSum, List.flatMap_cons, ab_app]
    push_cast; omega

end SB414239

open SB414239 in
theorem OMA.solution : type_of% @OMA.S_mo_414239.main := by
  show Part1 ∧ Part2 ∧ Part3 ∧ Part4
  unfold Part1 Part2 Part3 Part4
  refine ⟨⟨?_, tr_conj, ?_⟩, ?_, ⟨fun _ _ h => ev_rel h, fun _ _ h => ab_rel h, ?_, kw, ?_⟩,
    ⟨fun i => ?_, fun i => ?_, fun f => ?_⟩⟩
  · intro F
    rcases F with f | n | n
    · unfold IsSL2; cases f <;> decide
    · simp [IsSL2, matDet, kodairaMonodromy]
    · simp [IsSL2, matDet, kodairaMonodromy]
  · intro f
    have key : ∀ M : Mat2, matTrace M ≠ 2 → ¬ ConjugateInSL2 M matId := by
      rintro M hM ⟨P, hP, h⟩
      exact hM (tr_conj P M matId hP h)
    cases f <;> refine ⟨by decide, fun k hk1 hk2 => ?_, by decide, key _ (by decide)⟩ <;>
      simp only [isoOrder] at hk2 <;> interval_cases k <;> decide
  · intro f
    cases f <;> refine ⟨by decide, by decide, fun g => ?_⟩ <;> cases g <;> decide
  · intro u w
    have := ab_inv u
    rw [ab_app, ab_app]; omega
  · intro fs h
    have h1 := fsum fs
    have h2 := ab_rel h
    simp only [abelWord] at h2
    omega
  · fin_cases i <;> dsimp only <;> decide
  · fin_cases i <;> dsimp only <;> decide
  · cases f <;> decide
