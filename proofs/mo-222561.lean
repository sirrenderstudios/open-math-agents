-- Upstream: statements/mo-222561.lean (declaration OMA.S_mo_222561.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_222561
import Mathlib

open OMA.S_mo_222561

namespace OMA.S_mo_222561.Aux

theorem prime_of {p : ℕ} (h : IsPrimeNat p) : Prime (p : ℤ) := by
  obtain ⟨h2, hd⟩ := h
  refine ⟨by exact_mod_cast (show p ≠ 0 by omega), ?_, fun a b hab => ?_⟩
  · rw [Int.isUnit_iff]
    omega
  · simpa [Int.ofNat_eq_natCast] using hd a b (by simpa [Int.ofNat_eq_natCast] using hab)

theorem ex {p k : ℕ} {u : ℤ} (hp : Prime (p : ℤ)) (hu : ¬ (p : ℤ) ∣ u) :
    HasExactVal p k ((p : ℤ) ^ k * u) := by
  unfold HasExactVal
  simp only [Int.ofNat_eq_natCast, Nat.cast_pow]
  constructor
  · exact dvd_mul_right _ _
  · rw [pow_succ, mul_dvd_mul_iff_left (pow_ne_zero _ hp.ne_zero)]
    exact hu

theorem ndmul {P u v : ℤ} (hp : Prime P) (hu : ¬ P ∣ u) (hv : ¬ P ∣ v) : ¬ P ∣ u * v := by
  intro h
  rcases hp.dvd_mul.mp h with h | h
  · exact hu h
  · exact hv h

theorem ndneg {P u : ℤ} (hu : ¬ P ∣ u) : ¬ P ∣ -u := by
  rwa [dvd_neg]

theorem ndconst {p : ℕ} (hp : Prime (p : ℤ)) (h5 : 5 ≤ p) (i j : ℕ) :
    ¬ (p : ℤ) ∣ 2 ^ i * 3 ^ j := by
  intro h
  have h5' : (5 : ℤ) ≤ p := by exact_mod_cast h5
  rcases hp.dvd_mul.mp h with h | h
  · have := Int.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow h)
    omega
  · have := Int.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow h)
    omega

theorem ndunit {p : ℕ} (hp : Prime (p : ℤ)) (e : ℤ) {n : ℕ} (hn : 1 ≤ n) :
    ¬ (p : ℤ) ∣ 1 + e * (p : ℤ) ^ n := by
  intro h
  have h2 : (p : ℤ) ∣ e * (p : ℤ) ^ n := Dvd.dvd.mul_left (dvd_pow_self _ (by omega)) _
  have h3 : (p : ℤ) ∣ 1 := by
    have := dvd_sub h h2
    simpa using this
  exact hp.not_isUnit (isUnit_of_dvd_one h3)

end OMA.S_mo_222561.Aux

open OMA.S_mo_222561.Aux in
theorem OMA.solution : type_of% @OMA.S_mo_222561.main := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro a b x y h
    linear_combination (y * y * (2 * a * x * x - y * y - (x * x * x + a * x * x + b * x))) * h
  · intro a b; simp only [c4E2, c4E1]; ring
  · intro a b; simp only [discE2, discE1]; ring
  · intro a b; simp only [discE2, discE1]; ring
  intro p hpn h5
  have hp := prime_of hpn
  have c16 : ¬ (p : ℤ) ∣ 2 ^ 4 * 3 ^ 0 := ndconst hp h5 4 0
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    simp only [Int.ofNat_eq_natCast, Nat.cast_pow]
    refine ⟨?_, ?_, ?_, ?_⟩
    · have e : c4E1 1 ((p : ℤ) ^ n) = (p : ℤ) ^ 0 * ((2 ^ 4 * 3 ^ 0) * (1 + (-3) * (p : ℤ) ^ n)) := by
        simp only [c4E1]; ring
      rw [e]; exact ex hp (ndmul hp c16 (ndunit hp _ hn))
    · have e : c4E2 1 ((p : ℤ) ^ n) = (p : ℤ) ^ 0 * ((2 ^ 4 * 3 ^ 0) * (1 + 12 * (p : ℤ) ^ n)) := by
        simp only [c4E2, c4E1]; ring
      rw [e]; exact ex hp (ndmul hp c16 (ndunit hp _ hn))
    · have e : discE1 1 ((p : ℤ) ^ n) = (p : ℤ) ^ (2 * n) * ((2 ^ 4 * 3 ^ 0) * (1 + (-4) * (p : ℤ) ^ n)) := by
        simp only [discE1]; ring
      rw [e]; exact ex hp (ndmul hp c16 (ndunit hp _ hn))
    · have e : discE2 1 ((p : ℤ) ^ n) = (p : ℤ) ^ n * ((2 ^ 8 * 3 ^ 0) *
          ((1 + (-4) * (p : ℤ) ^ n) * (1 + (-4) * (p : ℤ) ^ n))) := by
        simp only [discE2, discE1]; ring
      rw [e]
      exact ex hp (ndmul hp (ndconst hp h5 8 0) (ndmul hp (ndunit hp _ hn) (ndunit hp _ hn)))
  · intro n hn
    simp only [Int.ofNat_eq_natCast, Nat.cast_pow]
    refine ⟨?_, ?_, ?_, ?_⟩
    · have e : c4E1 (p : ℤ) ((p : ℤ) ^ (n + 2)) = (p : ℤ) ^ 2 * ((2 ^ 4 * 3 ^ 0) * (1 + (-3) * (p : ℤ) ^ n)) := by
        simp only [c4E1]; ring
      rw [e]; exact ex hp (ndmul hp c16 (ndunit hp _ hn))
    · have e : c4E2 (p : ℤ) ((p : ℤ) ^ (n + 2)) = (p : ℤ) ^ 2 * ((2 ^ 4 * 3 ^ 0) * (1 + 12 * (p : ℤ) ^ n)) := by
        simp only [c4E2, c4E1]; ring
      rw [e]; exact ex hp (ndmul hp c16 (ndunit hp _ hn))
    · have e : discE1 (p : ℤ) ((p : ℤ) ^ (n + 2)) = (p : ℤ) ^ (6 + 2 * n) * ((2 ^ 4 * 3 ^ 0) * (1 + (-4) * (p : ℤ) ^ n)) := by
        simp only [discE1]; ring
      rw [e]; exact ex hp (ndmul hp c16 (ndunit hp _ hn))
    · have e : discE2 (p : ℤ) ((p : ℤ) ^ (n + 2)) = (p : ℤ) ^ (6 + n) * ((2 ^ 8 * 3 ^ 0) *
          ((1 + (-4) * (p : ℤ) ^ n) * (1 + (-4) * (p : ℤ) ^ n))) := by
        simp only [discE2, discE1]; ring
      rw [e]
      exact ex hp (ndmul hp (ndconst hp h5 8 0) (ndmul hp (ndunit hp _ hn) (ndunit hp _ hn)))
  · simp only [Int.ofNat_eq_natCast, Nat.cast_pow]
    refine ⟨?_, ?_, ?_, ?_⟩
    · have e : c4E1 0 ((p : ℤ) ^ 2) = (p : ℤ) ^ 2 * (-(2 ^ 4 * 3 ^ 1)) := by
        simp only [c4E1]; ring
      rw [e]; exact ex hp (ndneg (ndconst hp h5 4 1))
    · have e : c4E2 0 ((p : ℤ) ^ 2) = (p : ℤ) ^ 2 * (2 ^ 6 * 3 ^ 1) := by
        simp only [c4E2, c4E1]; ring
      rw [e]; exact ex hp (ndconst hp h5 6 1)
    · have e : discE1 0 ((p : ℤ) ^ 2) = (p : ℤ) ^ 6 * (-(2 ^ 6 * 3 ^ 0)) := by
        simp only [discE1]; ring
      rw [e]; exact ex hp (ndneg (ndconst hp h5 6 0))
    · have e : discE2 0 ((p : ℤ) ^ 2) = (p : ℤ) ^ 6 * (2 ^ 12 * 3 ^ 0) := by
        simp only [discE2, discE1]; ring
      rw [e]; exact ex hp (ndconst hp h5 12 0)
