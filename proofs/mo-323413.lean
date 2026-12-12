-- Upstream: statements/mo-323413.lean (declaration OMA.S_mo_323413.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_323413
import Mathlib

open OMA.S_mo_323413

theorem OMA.solution : type_of% @OMA.S_mo_323413.main := by
  intro n m hn hm
  haveI : NeZero n := ⟨hn.ne'⟩
  haveI : NeZero (n * m) := ⟨(Nat.mul_pos hn hm).ne'⟩
  have hf : zmultiplesHom (ZMod (n * m)) ((m : ℕ) : ZMod (n * m)) (n : ℤ) = 0 := by
    rw [zmultiplesHom_apply, natCast_zsmul, nsmul_eq_mul, ← Nat.cast_mul, ZMod.natCast_self]
  obtain ⟨ι, hι⟩ : ∃ ι : ZMod n →+ ZMod (n * m),
      ι = ZMod.lift n ⟨zmultiplesHom (ZMod (n * m)) ((m : ℕ) : ZMod (n * m)), hf⟩ := ⟨_, rfl⟩
  have hk : ∀ k : ℕ, ι (k : ZMod n) = ((m * k : ℕ) : ZMod (n * m)) := by
    intro k
    rw [hι, ← Int.cast_natCast (R := ZMod n) k, ZMod.lift_coe]
    simp [mul_comm]
  refine ⟨ι, hk, ?_, ZMod.castHom_surjective _, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    rw [← ZMod.natCast_zmod_val x, hk, ZMod.natCast_eq_zero_iff, mul_comm n m] at hx
    rw [← ZMod.natCast_zmod_val x, ZMod.natCast_eq_zero_iff]
    exact (Nat.mul_dvd_mul_iff_left hm).1 hx
  · ext x
    simp only [Set.mem_range, Set.mem_setOf_eq, ZMod.castHom_apply]
    constructor
    · rintro ⟨y, rfl⟩
      rw [← ZMod.natCast_zmod_val y, hk, ZMod.cast_natCast (dvd_mul_left m n), Nat.cast_mul,
        ZMod.natCast_self, zero_mul]
    · intro h
      rw [← ZMod.natCast_zmod_val x, ZMod.cast_natCast (dvd_mul_left m n),
        ZMod.natCast_eq_zero_iff] at h
      obtain ⟨k, hk'⟩ := h
      refine ⟨(k : ZMod n), ?_⟩
      rw [hk, ← hk', ZMod.natCast_zmod_val]
