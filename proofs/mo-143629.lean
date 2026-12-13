import OMAStatements.S_mo_143629
import Mathlib

open OMA.S_mo_143629

theorem OMA.solution : type_of% @OMA.S_mo_143629.main := by
  have hbase : ∀ y : List Bool, y ∈ baseLang ↔ y = [true, false] ∨ y = [false, false] :=
    fun y => Iff.rfl
  have A : ∀ S : List (List Bool), (∀ y ∈ S, y ∈ baseLang) →
      Even S.flatten.length ∧
        ∀ k : ℕ, 2 * k + 1 < S.flatten.length → S.flatten[2 * k + 1]? = some false := by
    intro S
    induction S with
    | nil => intro _; exact ⟨by simp, fun k h => by simp at h⟩
    | cons y S ih =>
      intro h
      obtain ⟨a, rfl⟩ : ∃ a, y = [a, false] := by
        rcases (hbase y).1 (h y List.mem_cons_self) with e | e
        · exact ⟨true, e⟩
        · exact ⟨false, e⟩
      obtain ⟨ih1, ih2⟩ := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
      have e : ([a, false] :: S).flatten = a :: false :: S.flatten := by simp
      rw [e]
      refine ⟨?_, fun k hk => ?_⟩
      · obtain ⟨m, hm⟩ := ih1
        exact ⟨m + 1, by simp only [List.length_cons]; omega⟩
      · rcases k with _ | k
        · rfl
        · have h3 := ih2 k (by simp only [List.length_cons] at hk; omega)
          show (a :: false :: S.flatten)[2 * k + 1 + 1 + 1]? = some false
          rw [List.getElem?_cons_succ, List.getElem?_cons_succ]
          exact h3
  have B : ∀ (n : ℕ) (w : List Bool), w.length = 2 * n →
      (∀ k : ℕ, 2 * k + 1 < w.length → w[2 * k + 1]? = some false) → w ∈ R0 := by
    intro n
    induction n with
    | zero =>
      intro w hw _
      have : w = [] := List.length_eq_zero_iff.1 (by omega)
      rw [this]
      exact Language.nil_mem_kstar _
    | succ n ih =>
      intro w hw h
      rcases w with _ | ⟨a, _ | ⟨b, t⟩⟩
      · simp at hw
      · simp at hw
        omega
      · have hb : b = false := by
          have h0 := h 0 (by simp)
          simpa using h0
        subst hb
        have ht : t ∈ R0 := by
          refine ih t (by simp only [List.length_cons] at hw; omega) (fun k hk => ?_)
          have h1 := h (k + 1) (by simp only [List.length_cons]; omega)
          have h2 : (a :: false :: t)[2 * k + 1 + 1 + 1]? = some false := h1
          rw [List.getElem?_cons_succ, List.getElem?_cons_succ] at h2
          exact h2
        obtain ⟨S, rfl, hS⟩ := Language.mem_kstar.1 ht
        refine Language.mem_kstar.2 ⟨[a, false] :: S, by simp, ?_⟩
        intro y hy
        rcases List.mem_cons.1 hy with e | e
        · rw [e, hbase]
          cases a
          · exact Or.inr rfl
          · exact Or.inl rfl
        · exact hS y e
  intro w
  constructor
  · intro hw
    obtain ⟨S, rfl, hS⟩ := Language.mem_kstar.1 hw
    obtain ⟨h1, h2⟩ := A S hS
    refine ⟨h1, fun k h => ?_⟩
    have h3 := h2 k h
    rw [List.getElem?_eq_getElem h] at h3
    exact Option.some.inj h3
  · rintro ⟨⟨m, hm⟩, h⟩
    refine B m w (by omega) (fun k hk => ?_)
    rw [List.getElem?_eq_getElem hk, h k hk]
