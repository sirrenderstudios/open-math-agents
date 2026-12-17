-- Upstream: statements/mo-260930.lean (declaration OMA.S_mo_260930.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_260930
import Mathlib

open OMA.S_mo_260930

namespace OMA.S_mo_260930.Aux

theorem gcd_cycle {CH2 EndA : Type} [AddCommGroup CH2] [Ring EndA]
    (U : UniversalCycleSystem CH2 EndA) (n m : ℕ) (Z1 Z2 : CH2)
    (h1 : U.albaneseAction Z1 = (n : EndA)) (h2 : U.albaneseAction Z2 = (m : EndA)) :
    ∃ Z, U.albaneseAction Z = ((Nat.gcd n m : ℕ) : EndA) := by
  refine ⟨Nat.gcdA n m • Z1 + Nat.gcdB n m • Z2, ?_⟩
  rw [map_add, map_zsmul, map_zsmul, h1, h2]
  have e := Nat.gcd_eq_gcd_ab n m
  have : ((Nat.gcd n m : ℕ) : EndA) = (((Nat.gcd n m : ℕ) : ℤ) : EndA) := by push_cast; rfl
  rw [this, e]
  push_cast
  simp only [zsmul_eq_mul]
  rw [Int.cast_comm (n.gcdA m), Int.cast_comm (n.gcdB m)]

theorem list_cycle {CH2 EndA : Type} [AddCommGroup CH2] [Ring EndA]
    (U : UniversalCycleSystem CH2 EndA) (Ns : List ℕ)
    (h : ∀ n ∈ Ns, HasMultipleUniversalZeroCycle U n) :
    ∃ Z, U.albaneseAction Z = ((listGcd Ns : ℕ) : EndA) := by
  induction Ns with
  | nil => exact ⟨0, by simp [listGcd]⟩
  | cons n ns ih =>
    obtain ⟨Z', hZ'⟩ := ih (fun k hk => h k (List.mem_cons_of_mem _ hk))
    obtain ⟨_, Z, hZ⟩ := h n List.mem_cons_self
    exact gcd_cycle U n (listGcd ns) Z Z' hZ hZ'

end OMA.S_mo_260930.Aux

open OMA.S_mo_260930.Aux in
theorem OMA.solution : type_of% @OMA.S_mo_260930.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro _ _ _ _ _ _ _ _ P ⟨Zc, hZc⟩
    have e : P.uS.albaneseAction (P.pullPush Zc) = (P.indexN : _) := by
      rw [P.compat, hZc, P.endMap_one]
    refine ⟨⟨P.indexN_pos, _, e⟩, fun h1 => ⟨P.pullPush Zc, ?_⟩⟩
    rw [IsUniversalZeroCycle, e, h1, Nat.cast_one]
  · intro CH2 EndA _ _ U
    refine ⟨fun N1 N2 ⟨p1, Z1, h1⟩ ⟨p2, Z2, h2⟩ => ?_, fun Ns hNs hg => ?_⟩
    · obtain ⟨Z, hZ⟩ := gcd_cycle U N1 N2 Z1 Z2 h1 h2
      refine ⟨⟨Nat.gcd_pos_of_pos_left _ p1, Z, hZ⟩, fun hc => ⟨Z, ?_⟩⟩
      rw [IsUniversalZeroCycle, hZ, hc, Nat.cast_one]
    · obtain ⟨Z, hZ⟩ := list_cycle U Ns hNs
      exact ⟨Z, by rw [IsUniversalZeroCycle, hZ, hg, Nat.cast_one]⟩
  · intro _ _ _ _ _ _ _ _ U1 U2 f φ hc
    refine ⟨fun ⟨Z, hZ⟩ => ⟨f Z, ?_⟩, fun N ⟨hN, Z, hZ⟩ => ⟨hN, f Z, ?_⟩⟩
    · rw [IsUniversalZeroCycle, hc, hZ, map_one]
    · rw [hc, hZ, map_natCast]
  · intro CH2 EndA _ _ U deg hdeg d hd hdiv
    have hN : ∀ N : ℕ, deg (N : EndA) = (N : ℤ) := by
      intro N
      rw [← nsmul_one, map_nsmul, hdeg, nsmul_eq_mul, mul_one]
    refine ⟨fun ⟨Z, hZ⟩ => ?_, fun N ⟨_, Z, hZ⟩ => ?_⟩
    · have := hdiv Z
      rw [IsUniversalZeroCycle] at hZ
      rw [hZ, hdeg] at this
      have : (d : ℤ) ≤ 1 := Int.le_of_dvd one_pos this
      omega
    · have := hdiv Z
      rw [hZ, hN] at this
      exact_mod_cast this
  · refine ⟨⟨⟨AddMonoidHom.fst ℤ ℤ, one_ne_zero⟩, ⟨by norm_num, (2, 0), rfl⟩,
      ⟨by norm_num, (3, 0), rfl⟩, ⟨(1, 0), rfl⟩⟩, ?_⟩
    refine ⟨⟨zmultiplesHom ℤ 2, one_ne_zero⟩, ⟨by norm_num, 1, by simp⟩, ?_, ?_⟩
    · rintro ⟨Z, hZ⟩
      simp [IsUniversalZeroCycle] at hZ
      omega
    · rintro N ⟨_, Z, hZ⟩
      simp at hZ
      omega
