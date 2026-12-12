-- Upstream: statements/mo-375366.lean (declaration OMA.S_mo_375366.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_375366
import Mathlib

open OMA.S_mo_375366

namespace SB375366

lemma blL (r : ℕ) (h1 : 1 ≤ r) (h8 : r ≤ 8) (a : ℤ) (b : Fin r → ℤ)
    (hL1 : a * a - ∑ i, b i * b i = -1) (hL2 : 3 * a - ∑ i, b i = 1) :
    0 ≤ a - b ⟨0, h1⟩ := by
  set i0 : Fin r := ⟨0, h1⟩
  set s := Finset.univ.erase i0
  have e1 : ∑ i, b i = b i0 + ∑ i ∈ s, b i :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ i0)).symm
  have e2 : ∑ i, b i * b i = b i0 * b i0 + ∑ i ∈ s, b i * b i :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ i0)).symm
  have hcs : (∑ i ∈ s, b i) ^ 2 ≤ (s.card : ℤ) * ∑ i ∈ s, b i ^ 2 := sq_sum_le_card_mul_sum_sq
  have hcard : (s.card : ℤ) ≤ 7 := by
    have : s.card = r - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    rw [this]
    omega
  have hq : 0 ≤ ∑ i ∈ s, b i ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hsq : ∑ i ∈ s, b i ^ 2 = ∑ i ∈ s, b i * b i :=
    Finset.sum_congr rfl (fun i _ => sq (b i))
  have h7 : (∑ i ∈ s, b i) ^ 2 ≤ 7 * ∑ i ∈ s, b i * b i := by
    rw [← hsq]
    nlinarith [mul_le_mul_of_nonneg_right hcard hq]
  have hS : ∑ i ∈ s, b i = 3 * a - 1 - b i0 := by linarith
  have hQ : ∑ i ∈ s, b i * b i = a * a + 1 - b i0 * b i0 := by linarith
  rw [hS, hQ] at h7
  by_contra hneg
  have ht : 1 ≤ b i0 - a := by omega
  nlinarith [h7, sq_nonneg (a - 5 * b i0 + 2), sq_nonneg (b i0 - a - 1), ht]

end SB375366

theorem OMA.solution : type_of% @OMA.S_mo_375366.main := by
  refine ⟨fun S => ⟨?_, fun D => dvd_mul_right 2 _, fun D => ?_, ?_⟩,
    ⟨fun D => ?_, ?_, fun D hD => ?_⟩, fun S => ⟨?_, ?_, ?_⟩⟩
  · cases S with
    | P2 => decide
    | P1xP1 => decide
    | Bl r h1 h8 => simp [inter, antiCan, delPezzoDeg]
  · cases S with
    | P2 => exact ⟨D, by simp [inter, antiCan, antiCanDiv]⟩
    | P1xP1 =>
      obtain ⟨a, b⟩ := D
      exact ⟨a + b, by simp only [inter, antiCan, antiCanDiv]; ring⟩
    | Bl r h1 h8 => exact one_dvd _
  · cases S with
    | P2 => exact ⟨1, by decide⟩
    | P1xP1 => exact ⟨(1, 0), by decide⟩
    | Bl r h1 h8 =>
      refine ⟨(0, fun i => if i = ⟨0, h1⟩ then -1 else 0), ?_⟩
      simp [inter, antiCan, antiCanDiv]
  · exact ⟨D, by simp [inter, antiCan]⟩
  · rintro ⟨D, hD⟩
    simp [inter, antiCan] at hD
    omega
  · simp [inter, picZero] at hD ⊢
    exact hD
  · cases S with
    | P2 => decide
    | P1xP1 => decide
    | Bl r h1 h8 => exact ⟨fun _ => one_dvd _, fun _ => by intro h; cases h⟩
  · cases S with
    | P2 =>
      constructor
      · intro h; exact absurd rfl h
      · rintro ⟨D, hD⟩
        simp [inter, antiCan] at hD
        omega
    | P1xP1 => exact ⟨fun _ => ⟨(2, 0), by decide⟩, fun _ => by decide⟩
    | Bl r h1 h8 =>
      refine ⟨fun _ => ⟨(0, fun i => if i = ⟨0, h1⟩ then -4 else 0), ?_⟩, fun _ => by intro h; cases h⟩
      simp [inter, antiCan]
  · cases S with
    | P2 =>
      constructor
      · intro h; exact absurd rfl h
      · rintro ⟨F, hF0, hF2, -⟩
        exfalso
        simp [inter, picZero] at hF0 hF2
        exact hF0 hF2
    | P1xP1 =>
      refine ⟨fun _ => ⟨(1, 0), by decide, by decide, by decide, by decide, by decide, ?_⟩,
        fun _ => by decide⟩
      rintro ⟨a, b⟩ hL1 -
      exfalso
      simp only [inter] at hL1
      have h : 2 * (a * b) = -1 := by linarith [mul_comm a b]
      omega
    | Bl r h1 h8 =>
      refine ⟨fun _ => ⟨(1, fun i => if i = ⟨0, h1⟩ then 1 else 0), ?_, ?_, ?_, ?_, ?_, ?_⟩,
        fun _ => by intro h; cases h⟩
      · simp [picZero]
      · simp [inter]
      · simp [inter, antiCan]
      · simp [k3Inter, inter]
      · simp [k3Inter, inter, antiCan]
      · rintro ⟨a, b⟩ hL1 hL2
        simp only [inter, antiCan, one_mul] at hL1 hL2
        have := SB375366.blL r h1 h8 a b hL1 hL2
        simp [inter]
        linarith
