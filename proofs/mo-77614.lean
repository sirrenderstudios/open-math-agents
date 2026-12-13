-- Upstream: statements/mo-77614.lean (declaration OMA.S_mo_77614.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_77614
import Mathlib

open OMA.S_mo_77614

theorem OMA.solution : type_of% @OMA.S_mo_77614.main := by
  have h1 : ∀ {R : Type} [CommRing R] (M : Mat2 R) (Q : BinQuad R),
      (BinQuad.act M Q).disc = (M.det * M.det) * Q.disc := by
    intro R _ M Q
    simp only [BinQuad.disc, BinQuad.act, Mat2.det]
    ring
  refine ⟨h1, ?_, ?_, ?_, ?_, ?_⟩
  · intro R _ Q1 Q2 h
    obtain ⟨M, hM, rfl⟩ := h
    rw [h1, hM, one_mul]
  · intro Q
    obtain ⟨a, b, c⟩ := Q
    simp only [BinQuad.disc]
    rcases Int.even_or_odd b with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · left
      have : (k + k) * (k + k) - 4 * a * c = 4 * (k * k - a * c) := by ring
      rw [this]
      generalize k * k - a * c = m
      omega
    · right
      have : (2 * k + 1) * (2 * k + 1) - 4 * a * c = 4 * (k * k + k - a * c) + 1 := by ring
      rw [this]
      generalize k * k + k - a * c = m
      omega
  · intro R _ H u a b
    have e : H.sym (u * u * a) b = H.sym a b := by
      rw [H.sym_mul_L, H.sym_mul_L]; simp
    refine ⟨e, ?_, ?_⟩
    · simp [hasseWitt, e]
    · simp [hasseWitt, H.sym_one_L]
  · refine ⟨⟨1, 0, 11⟩, ⟨3, 2, 4⟩, ⟨3, -10, 3, 2⟩, 6, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [BinQuad.disc]
    · simp [Mat2.det]
    · norm_num
    · intro u v
      simp only [BinQuad.eval]
      ring
    · exact ⟨1, 0, by simp [BinQuad.eval]⟩
    · rintro ⟨u, v, h⟩
      simp only [BinQuad.eval] at h
      have hv : v = 0 := by
        by_contra hv
        have : 1 ≤ v * v := by
          rcases lt_or_gt_of_ne hv with h' | h' <;> nlinarith
        nlinarith [sq_nonneg (3 * u + v)]
      subst hv
      have hu : u * u ≤ 0 := by nlinarith
      have : u = 0 := by nlinarith [sq_nonneg u]
      subst this
      simp at h
    · rintro ⟨M, -, h⟩
      have ha := congrArg BinQuad.a h
      simp only [BinQuad.act] at ha
      have hv : M.m21 = 0 := by
        by_contra hv
        have : 1 ≤ M.m21 * M.m21 := by
          rcases lt_or_gt_of_ne hv with h' | h' <;> nlinarith
        nlinarith [sq_nonneg M.m11]
      rw [hv] at ha
      have h3 : M.m11 * M.m11 = 3 := by linarith
      have hl : -2 < M.m11 := by nlinarith
      have hr : M.m11 < 2 := by nlinarith
      generalize M.m11 = z at *
      interval_cases z <;> omega
  · intro p hp n hn
    have hpz : (1 : Int) < (p : Int) := by exact_mod_cast hp
    have hp0 : (p : Int) ≠ 0 := by omega
    have hfin : FiniteMultiplicity (p : Int) n := by
      rw [Int.finiteMultiplicity_iff]
      refine ⟨?_, hn⟩
      simp; omega
    obtain ⟨u, hu, hnd⟩ := hfin.exists_eq_pow_mul_and_not_dvd
    have key : ∀ (k k' : Nat) (u u' : Int), (p : Int) ^ k * u = (p : Int) ^ k' * u' →
        ¬ ((p : Int) ∣ u) → ¬ k < k' := by
      intro k k' u u' h hd hlt
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hlt
      apply hd
      have : (p : Int) ^ k * u = (p : Int) ^ k * ((p : Int) * ((p : Int) ^ d * u')) := by
        rw [h]; ring
      have := mul_left_cancel₀ (pow_ne_zero k hp0) this
      exact ⟨_, this⟩
    refine ⟨multiplicity (p : Int) n, u, ?_, ?_, ?_⟩
    · simp only [Int.ofNat_eq_natCast]; push_cast; exact hu
    · simpa using hnd
    · intro k' u' h' hd'
      simp only [Int.ofNat_eq_natCast] at h' hd'
      push_cast at h'
      have e : (p : Int) ^ k' * u' = (p : Int) ^ (multiplicity (p : Int) n) * u := by
        rw [← h', ← hu]
      have hk : k' = multiplicity (p : Int) n := by
        have a1 := key _ _ _ _ e hd'
        have a2 := key _ _ _ _ e.symm hnd
        omega
      refine ⟨hk, ?_⟩
      rw [hk] at e
      exact mul_left_cancel₀ (pow_ne_zero _ hp0) e
