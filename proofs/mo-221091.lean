-- Upstream: statements/mo-221091.lean (declaration OMA.S_mo_221091.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_221091
import Mathlib

namespace OMA.S_mo_221091

theorem sb_rel (i : Fin 4) :
    higmanGen i * higmanGen (i + 1) * (higmanGen i)⁻¹ = higmanGen (i + 1) ^ 2 := by
  have h := PresentedGroup.one_of_mem (rels := Set.range higmanRel) ⟨i, rfl⟩
  simp only [higmanRel, map_mul, map_inv, map_pow] at h
  exact mul_inv_eq_one.1 h

theorem sb_conj {K : Type*} [Group K] (a b : K) (h : a * b * a⁻¹ = b ^ 2) (k : ℕ) :
    a ^ k * b * (a ^ k)⁻¹ = b ^ (2 ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc a ^ (k + 1) * b * (a ^ (k + 1))⁻¹ = a * (a ^ k * b * (a ^ k)⁻¹) * a⁻¹ := by group
      _ = (a * b * a⁻¹) ^ (2 ^ k) := by rw [ih, conj_pow]
      _ = b ^ (2 ^ (k + 1)) := by rw [h, ← pow_mul, pow_succ']

theorem sb_kill {K : Type*} [Group K] (x : Fin 4 → K)
    (h : ∀ i, x i * x (i + 1) * (x i)⁻¹ = x (i + 1) ^ 2) (i : Fin 4) (hi : x i = 1) :
    ∀ j, x j = 1 := by
  have step : ∀ i, x i = 1 → x (i + 1) = 1 := fun i hi => by
    have e := h i
    rw [hi, one_mul, inv_one, mul_one, pow_two] at e
    exact mul_left_cancel (e.symm.trans (mul_one _).symm)
  have a1 := step _ hi
  have a2 := step _ a1
  have a3 := step _ a2
  intro j
  fin_cases i <;> fin_cases j <;> first | exact hi | exact a1 | exact a2 | exact a3

theorem sb_nt (n m : ℕ) (hn : 0 < n) (hm : 1 < m) (h : m ∣ 2 ^ n - 1) :
    1 < n ∧ n.minFac < m.minFac := by
  have hp : m.minFac.Prime := Nat.minFac_prime (by omega)
  set p := m.minFac
  have hpd : p ∣ 2 ^ n - 1 := (Nat.minFac_dvd m).trans h
  have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hp2 : p ≠ 2 := by
    rintro hp2
    rw [hp2] at hpd
    have : 2 ∣ 2 ^ n := dvd_pow_self 2 hn.ne'
    omega
  have cop : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).2 (Ne.symm hp2)
  have hF : p ∣ 2 ^ (p - 1) - 1 := by
    have := Nat.ModEq.pow_totient cop
    rw [Nat.totient_prime hp] at this
    exact (Nat.modEq_iff_dvd' Nat.one_le_two_pow).1 this.symm
  have hg : p ∣ 2 ^ (Nat.gcd n (p - 1)) - 1 := by
    rw [← Nat.pow_sub_one_gcd_pow_sub_one]
    exact Nat.dvd_gcd hpd hF
  have hd0 : 0 < Nat.gcd n (p - 1) := Nat.gcd_pos_of_pos_left _ hn
  have hd1 : Nat.gcd n (p - 1) ≠ 1 := by
    intro e
    rw [e] at hg
    exact hp.one_lt.ne' (Nat.dvd_one.1 hg)
  have hdn : Nat.gcd n (p - 1) ≤ n := Nat.le_of_dvd hn (Nat.gcd_dvd_left _ _)
  have hdp : Nat.gcd n (p - 1) ≤ p - 1 :=
    Nat.le_of_dvd (by have := hp.two_le; omega) (Nat.gcd_dvd_right _ _)
  have hmf : n.minFac ≤ Nat.gcd n (p - 1) := Nat.minFac_le_of_dvd (by omega) (Nat.gcd_dvd_left _ _)
  have := hp.two_le
  omega

theorem sb_main :
    (∀ i : Fin 4,
      higmanGen i * higmanGen (i + 1) * (higmanGen i)⁻¹ = higmanGen (i + 1) ^ 2) ∧
    (∀ (i : Fin 4) (k : ℕ),
      higmanGen i ^ k * higmanGen (i + 1) * (higmanGen i ^ k)⁻¹ =
        higmanGen (i + 1) ^ (2 ^ k)) ∧
    (∀ (K : Type) [Group K] (φ : HigmanGroup →* K),
      (∃ i : Fin 4, φ (higmanGen i) = 1) → ∀ g : HigmanGroup, φ g = 1) ∧
    (∀ (A : Type) [CommGroup A] (φ : HigmanGroup →* A) (g : HigmanGroup), φ g = 1) ∧
    (∀ (H : Type) [Group H] [Fintype H] (φ : HigmanGroup →* H) (g : HigmanGroup),
      φ g = 1) := by
  have hrel : ∀ {K : Type} [Group K] (φ : HigmanGroup →* K) (i : Fin 4),
      φ (higmanGen i) * φ (higmanGen (i + 1)) * (φ (higmanGen i))⁻¹ = φ (higmanGen (i + 1)) ^ 2 := by
    intro K _ φ i
    rw [← map_inv, ← map_mul, ← map_mul, ← map_pow, sb_rel]
  have kill : ∀ (K : Type) [Group K] (φ : HigmanGroup →* K),
      (∃ i : Fin 4, φ (higmanGen i) = 1) → ∀ g : HigmanGroup, φ g = 1 := by
    rintro K _ φ ⟨i, hi⟩ g
    have hall := sb_kill (fun j => φ (higmanGen j)) (hrel φ) i hi
    have e : φ = 1 := PresentedGroup.ext fun j => hall j
    rw [e, MonoidHom.one_apply]
  refine ⟨sb_rel, fun i k => sb_conj _ _ (sb_rel i) k, kill, ?_, ?_⟩
  · intro A _ φ g
    refine kill A φ ⟨1, ?_⟩ g
    have e := hrel φ 0
    rw [mul_comm (φ (higmanGen 0)), mul_inv_cancel_right, pow_two] at e
    exact mul_left_cancel (e.symm.trans (mul_one _).symm)
  · intro H _ _ φ g
    refine kill H φ ⟨0, ?_⟩ g
    set x : Fin 4 → H := fun j => φ (higmanGen j)
    have hpos : ∀ i, 0 < orderOf (x i) := fun i => orderOf_pos _
    have hdiv : ∀ i, orderOf (x (i + 1)) ∣ 2 ^ orderOf (x i) - 1 := by
      intro i
      apply orderOf_dvd_of_pow_eq_one
      have e := sb_conj (x i) (x (i + 1)) (hrel φ i) (orderOf (x i))
      rw [pow_orderOf_eq_one, one_mul, inv_one, mul_one] at e
      have e2 : x (i + 1) ^ (2 ^ orderOf (x i) - 1) * x (i + 1) = 1 * x (i + 1) := by
        rw [← pow_succ, Nat.sub_add_cancel Nat.one_le_two_pow, one_mul, ← e]
      exact mul_right_cancel e2
    rw [← orderOf_eq_one_iff]
    by_contra h0
    have h0' : 1 < orderOf (x 0) := lt_of_le_of_ne (hpos 0) (fun e => h0 e.symm)
    obtain ⟨a3, b3⟩ := sb_nt _ _ (hpos 3) h0' (hdiv 3)
    obtain ⟨a2, b2⟩ := sb_nt _ _ (hpos 2) a3 (hdiv 2)
    obtain ⟨a1, b1⟩ := sb_nt _ _ (hpos 1) a2 (hdiv 1)
    obtain ⟨_, b0⟩ := sb_nt _ _ (hpos 0) a1 (hdiv 0)
    exact absurd (b0.trans (b1.trans (b2.trans b3))) (lt_irrefl _)

end OMA.S_mo_221091

theorem OMA.solution : type_of% @OMA.S_mo_221091.main := OMA.S_mo_221091.sb_main
