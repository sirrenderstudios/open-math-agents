-- Upstream: statements/mo-255650.lean (declaration OMA.S_mo_255650.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_255650
import Mathlib

open OMA.S_mo_255650

theorem OMA.solution : type_of% @OMA.S_mo_255650.main := by
  have hcount : ∀ l : List Nat, (∀ d ∈ l, 4 ≤ d) → l.length = countEq4 l + countGe5 l := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons x xs ih =>
      intro h
      have hx := h x (by simp)
      have := ih (fun d hd => h d (by simp [hd]))
      simp only [List.length_cons, countEq4, countGe5]
      split_ifs <;> omega
  have hexc : ∀ l : List Nat, (∀ d ∈ l, 4 ≤ d) →
      negCurvExcess l + 4 * l.length = listSum l ∧ countGe5 l ≤ negCurvExcess l := by
    intro l
    induction l with
    | nil => intro _; simp [negCurvExcess, listSum, countGe5]
    | cons x xs ih =>
      intro h
      have hx := h x (by simp)
      have := ih (fun d hd => h d (by simp [hd]))
      simp only [negCurvExcess, List.map_cons, listSum, List.length_cons, countGe5] at this ⊢
      split_ifs <;> omega
  have hbd : ∀ l : List Nat, (∀ d ∈ l, 1 ≤ d) → l.length ≤ listSum l := by
    intro l
    induction l with
    | nil => intro _; simp [listSum]
    | cons x xs ih =>
      intro h
      have hx := h x (by simp)
      have := ih (fun d hd => h d (by simp [hd]))
      simp only [List.length_cons, listSum]
      omega
  have h3a : ∀ blocks : List Nat, listSum blocks < blocks.length → ∃ b ∈ blocks, b = 0 := by
    intro blocks hb
    by_contra hc
    push_neg at hc
    have := hbd blocks (fun d hd => Nat.one_le_iff_ne_zero.mpr (hc d hd))
    omega
  refine ⟨?_, ?_, ⟨h3a, ?_⟩, ?_⟩
  · intro dInt dBd A eInt h1 h2 h3 h4
    have := (hexc dInt h4).1
    omega
  · intro dInt dBd A eInt h1 h2 h3 h4 h5
    have e1 := hexc dInt h4
    have e2 := hbd dBd h5
    have e3 := hcount dInt h4
    have r1 : negCurvExcess dInt + 4 ≤ dBd.length := by omega
    have r2 : countGe5 dInt + 4 ≤ dBd.length := by omega
    have r3 : 4 * A + 20 ≤ 4 * countEq4 dInt + 6 * dBd.length := by omega
    refine ⟨r1, r2, r3, ?_⟩
    intro p q hq hA
    have k1 : 3 * q * dBd.length ≤ p * dBd.length * dBd.length := by
      have := Nat.mul_le_mul_right dBd.length hq
      linarith
    have k2 : q * (4 * A + 20) ≤ q * (4 * countEq4 dInt + 6 * dBd.length) :=
      Nat.mul_le_mul_left q r3
    nlinarith
  · intro dInt dBd blocks A eInt h1 h2 h3 h4 h5 h6 h7
    apply h3a
    have e1 := hexc dInt h4
    have e2 := hbd dBd h5
    omega
  · intro blocks A n p q k s r hl hs hA hr h1 h2
    refine ⟨h3a blocks (by omega), ?_⟩
    have k1 : q * A ≤ q * (k * s + r) := Nat.mul_le_mul_left q hA
    have k2 : q * r ≤ q * k := Nat.mul_le_mul_left q hr
    nlinarith
