-- Upstream: statements/mo-402420.lean (declaration OMA.S_mo_402420.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_402420
import Mathlib

open OMA.S_mo_402420

namespace SB402420

lemma omit_eq (a0 z : ℚ) : ∀ ps : List (ℚ × ℚ), (∀ p ∈ ps, p.1 ≠ a0) → mlOmit a0 ps z = mlSum ps z
  | [], _ => rfl
  | (a, c) :: ps, h => by
    have ha : a ≠ a0 := h (a, c) List.mem_cons_self
    rw [mlOmit, mlSum, if_neg ha, omit_eq a0 z ps (fun p hp => h p (List.mem_cons_of_mem _ hp))]

lemma split (z a0 c0 : ℚ) : ∀ ps : List (ℚ × ℚ), distinctPoles ps → (a0, c0) ∈ ps →
    mlSum ps z = c0 / (z - a0) + mlOmit a0 ps z
  | [], _, h => by simp at h
  | (a, c) :: ps, ⟨hd, hr⟩, h => by
    rcases List.mem_cons.mp h with h | h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      rw [mlSum, mlOmit, if_pos rfl, omit_eq _ z ps hd]
    · have ha : a ≠ a0 := fun e => hd (a0, c0) h e.symm
      rw [mlSum, mlOmit, if_neg ha, split z a0 c0 ps hr h]; ring

lemma dot_eq : ∀ (g : ℕ) (u v : Fin g → ℤ), dotG g u v = ∑ i, u i * v i
  | 0, _, _ => by simp [dotG]
  | k + 1, u, v => by
    rw [dotG, dot_eq k, Fin.sum_univ_castSucc, add_comm]; rfl

end SB402420

open SB402420 in
theorem OMA.solution : type_of% @OMA.S_mo_402420.main := by
  refine ⟨⟨fun ps hd a0 c0 hm z => split z a0 c0 ps hd hm, fun ps _ a0 _ _ p _ hp => sub_ne_zero.mpr (Ne.symm hp)⟩,
    ⟨fun w1 w2 e1 e2 he cs => ⟨fun ⟨h1, h2⟩ => ?_, fun h => by simp [h]⟩, fun c hc => by simpa [sumInt] using hc,
      fun c => by simp [sumInt]⟩, ⟨fun g h => ?_, fun g h => ?_, fun g h => ?_⟩⟩
  · by_contra hs
    have a1 : e1 = 0 := (mul_eq_zero.mp h1).resolve_left hs
    have a2 : e2 = 0 := (mul_eq_zero.mp h2).resolve_left hs
    exact he (by simp [a1, a2])
  · rw [dot_eq]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  · rw [dot_eq, Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg _]
    simp
  · constructor
    · intro hw; have := hw h; rw [dot_eq, Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg _] at this
      simpa using this
    · intro hz w; rw [dot_eq]; simp [hz]
