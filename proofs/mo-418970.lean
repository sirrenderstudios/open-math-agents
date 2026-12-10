-- Upstream: statements/mo-418970.lean (declaration OMA.S_mo_418970.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_418970
import Mathlib.Data.Rat.Defs
import Mathlib

namespace OMA.S_mo_418970

theorem actDT_apply (p : PolyD) (n : Nat) : actDT p n = ((n + 1 : Nat) : ℚ) * p n := by
  simp [actDT, actT, actD]

theorem actTD_apply (p : PolyD) (n : Nat) : actTD p n = ((n : Nat) : ℚ) * p n := by
  rcases n with _ | n
  · simp [actTD, actD]
  · simp [actTD, actD, actT]

theorem partA : (∀ (w : WeylPoly) (i j : Nat), mulT (mulD w) i j - mulD (mulT w) i j = w i j) ∧
      (∀ w : WeylPoly, inLeftIdealT w → inLeftIdealT (mulD w) ∧ inLeftIdealT (mulT w)) ∧
      (∀ (w : WeylPoly) (j : Nat),
        modT (mulD w) j = actD (modT w) j ∧ modT (mulT w) j = actT (modT w) j) := by
  refine ⟨fun w i j => ?_, fun w hw => ⟨fun j => ?_, fun j => ?_⟩, fun w j => ⟨?_, ?_⟩⟩
  · rcases i with _ | i <;> rcases j with _ | j <;> simp [mulT, mulD] <;> push_cast <;> ring
  · rcases j with _ | j
    · simp [mulD]
    · simp [mulD, hw j]
  · simp [mulT, hw (j + 1)]
  · rcases j with _ | j <;> simp [modT, mulD, actD]
  · simp [modT, mulT, actT]

theorem partB : (∀ (p : PolyD) (n : Nat), actDT p n = ((n + 1 : Nat) : ℚ) * p n) ∧
      (∀ p : PolyD, FinSupp p → FinSupp (actDT p)) ∧
      (∀ p : PolyD, actDT p = zeroPoly → p = zeroPoly) ∧
      (∀ q : PolyD, FinSupp q → ∃ p : PolyD, FinSupp p ∧ actDT p = q) ∧
      (∀ f : Laurent, FinSuppZ f → FinSuppZ (laurentMulT f)) ∧
      (∀ f g : Laurent, laurentMulT f = laurentMulT g → f = g) ∧
      (∀ g : Laurent, FinSuppZ g → ∃ f : Laurent, FinSuppZ f ∧ laurentMulT f = g) := by
  refine ⟨actDT_apply, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro p ⟨N, hN⟩
    exact ⟨N, fun j hj => by rw [actDT_apply, hN j hj, mul_zero]⟩
  · intro p hp
    funext n
    have := congrFun hp n
    rw [actDT_apply] at this
    simp only [zeroPoly] at this ⊢
    have hn : ((n + 1 : Nat) : ℚ) ≠ 0 := by positivity
    exact (mul_eq_zero.mp this).resolve_left hn
  · rintro q ⟨N, hN⟩
    refine ⟨fun n => q n / ((n + 1 : Nat) : ℚ), ⟨N, fun j hj => by simp [hN j hj]⟩, ?_⟩
    funext n
    rw [actDT_apply]
    have hn : ((n + 1 : Nat) : ℚ) ≠ 0 := by positivity
    field_simp
  · rintro f ⟨N, hN⟩
    refine ⟨N + 1, fun k hk => ?_⟩
    apply hN
    rcases hk with hk | hk
    · left; linarith
    · right; linarith
  · intro f g h
    funext k
    have := congrFun h (k + 1)
    simpa [laurentMulT] using this
  · rintro g ⟨N, hN⟩
    refine ⟨fun k => g (k + 1), ⟨N + 1, fun k hk => ?_⟩, ?_⟩
    · apply hN
      rcases hk with hk | hk
      · left; linarith
      · right; linarith
    · funext k
      simp [laurentMulT]

theorem partC : (∀ (p : PolyD) (n : Nat), actTD p n = ((n : Nat) : ℚ) * p n) ∧
      (∀ p : PolyD, FinSupp p → FinSupp (actTD p)) ∧
      (∀ p : PolyD, (FinSupp p ∧ actTD p = zeroPoly) ↔ ∃ c : ℚ, p = constPoly c) ∧
      (∀ c1 c2 : ℚ, constPoly c1 = constPoly c2 → c1 = c2) ∧
      constPoly 1 ≠ zeroPoly ∧
      (∀ q : PolyD, FinSupp q → ((∃ p : PolyD, FinSupp p ∧ actTD p = q) ↔ q 0 = 0)) ∧
      (¬ ∃ p : PolyD, FinSupp p ∧ actTD p = constPoly 1) ∧
      (∀ q : PolyD, FinSupp q →
        ∃ p : PolyD, FinSupp p ∧ q = addPoly (constPoly (q 0)) (actTD p)) := by
  refine ⟨actTD_apply, ?_, fun p => ⟨?_, ?_⟩, ?_, ?_, fun q hq => ⟨?_, ?_⟩, ?_, ?_⟩
  · rintro p ⟨N, hN⟩
    exact ⟨N, fun j hj => by rw [actTD_apply, hN j hj, mul_zero]⟩
  · rintro ⟨_, h⟩
    refine ⟨p 0, ?_⟩
    funext n
    rcases n with _ | n
    · simp [constPoly]
    · have := congrFun h (n + 1)
      rw [actTD_apply] at this
      simp only [zeroPoly] at this
      have hn : ((n + 1 : Nat) : ℚ) ≠ 0 := by positivity
      simp [constPoly, (mul_eq_zero.mp this).resolve_left hn]
  · rintro ⟨c, rfl⟩
    refine ⟨⟨1, fun j hj => ?_⟩, ?_⟩
    · simp [constPoly]; omega
    · funext n
      rw [actTD_apply]
      rcases n with _ | n <;> simp [constPoly, zeroPoly]
  · intro c1 c2 h
    simpa [constPoly] using congrFun h 0
  · intro h
    simpa [constPoly, zeroPoly] using congrFun h 0
  · rintro ⟨p, _, hp⟩
    rw [← hp, actTD_apply]
    simp
  · intro h0
    obtain ⟨N, hN⟩ := hq
    refine ⟨fun n => q n / (n : ℚ), ⟨N, fun j hj => by simp [hN j hj]⟩, ?_⟩
    funext n
    rw [actTD_apply]
    rcases n with _ | n
    · simp [h0]
    · have hn : ((n + 1 : Nat) : ℚ) ≠ 0 := by positivity
      field_simp
  · rintro ⟨p, _, hp⟩
    have := congrFun hp 0
    rw [actTD_apply] at this
    simp [constPoly] at this
  · intro q hq
    obtain ⟨N, hN⟩ := hq
    refine ⟨fun n => q n / (n : ℚ), ⟨N, fun j hj => by simp [hN j hj]⟩, ?_⟩
    funext n
    simp only [addPoly]
    rw [actTD_apply]
    rcases n with _ | n
    · simp [constPoly]
    · have hn : ((n + 1 : Nat) : ℚ) ≠ 0 := by positivity
      simp only [constPoly]
      field_simp
      simp

end OMA.S_mo_418970

open OMA.S_mo_418970 in
theorem OMA.solution : type_of% @OMA.S_mo_418970.main := ⟨partA, partB, partC⟩
