import OMAStatements.S_mo_398191
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_398191.main := by
  refine ⟨⟨by norm_num, fun k => by omega⟩, ⟨by norm_num, fun k => by omega⟩, ?_, ?_⟩
  · intro n a b _ ha hb
    constructor
    · rintro ⟨k, h | h⟩
      · exact ⟨k, by rw [← h, mul_comm]⟩
      · exact ⟨2 * k, by rw [← h]; ring⟩
    · rintro ⟨k, hk⟩
      exact ⟨k, Or.inl (by rw [hk, mul_comm])⟩
  · intro n m hn hm a b
    have hpow : 8 ≤ 2 ^ m := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
    have hmul : 8 * (n - 2) ≤ 2 ^ m * (n - 2) := Nat.mul_le_mul_right _ hpow
    have ha : a = 2 ^ m * (n - 2) - 1 := rfl
    have hb : b = 2 ^ m * n := rfl
    have ha1 : a + 1 = 2 ^ m * (n - 2) := by omega
    have hapos : 0 < a := by omega
    have hbig : n < a := by omega
    have e : (n - 2) * b = n * a + n := by
      rw [hb]
      calc (n - 2) * (2 ^ m * n) = n * (2 ^ m * (n - 2)) := by ring
        _ = n * (a + 1) := by rw [ha1]
        _ = n * a + n := by ring
    have hlt : n * a < (n - 2) * b := by omega
    have heven : 2 ∣ a + 1 := by
      rw [ha1]
      exact Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) _
    have hodd : Nat.Coprime a 2 := by
      refine ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 ?_).symm
      omega
    have hcop : Nat.Coprime a (2 ^ (m + 1)) := Nat.Coprime.pow_right _ hodd
    have hnd : ¬ a ∣ 2 * b := by
      intro hd
      have h1 : a ∣ n * 2 ^ (m + 1) := by
        rw [show n * 2 ^ (m + 1) = 2 * b by rw [hb]; ring]
        exact hd
      have h2 := Nat.le_of_dvd (by omega) (hcop.dvd_of_dvd_mul_right h1)
      omega
    exact ⟨hapos, hlt, fun k => ⟨fun h => hnd ⟨k, by rw [← h, mul_comm]⟩,
      fun h => hnd ⟨2 * k, by rw [← h]; ring⟩⟩⟩
