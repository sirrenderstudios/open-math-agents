-- Upstream: statements/mo-75325.lean (declaration OMA.S_mo_75325.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_75325
import Mathlib

open OMA.S_mo_75325

theorem OMA.solution : type_of% @OMA.S_mo_75325.main := by
  classical
  intro G Q _ _ π hπ L hL0 hLinv hLmul
  have hex : ∀ a : Q, ∃ n : ℕ, ∃ g : G, π g = a ∧ L g = n := by
    intro a
    obtain ⟨g, hg⟩ := hπ a
    exact ⟨L g, g, hg, rfl⟩
  let s : Q → G := fun a => (Nat.find_spec (hex a)).choose
  have hs1 : ∀ a, π (s a) = a := fun a => (Nat.find_spec (hex a)).choose_spec.1
  have hsL : ∀ a, L (s a) = Nat.find (hex a) := fun a => (Nat.find_spec (hex a)).choose_spec.2
  have hmin : ∀ g, L (s (π g)) ≤ L g := by
    intro g
    rw [hsL]
    exact Nat.find_min' _ ⟨g, rfl, rfl⟩
  have hs_one : s 1 = 1 := by
    have h := hmin 1
    rw [map_one, (hL0 1).2 rfl] at h
    exact (hL0 _).1 (by omega)
  have hinvle : ∀ c, L (s c⁻¹) ≤ L (s c) := by
    intro c
    have h := hmin (s c)⁻¹
    rw [map_inv, hs1, hLinv] at h
    exact h
  refine ⟨s, hs1, hmin, ?_, ?_, ?_, ?_, ?_⟩
  · intro R hR
    constructor
    · intro a b
      constructor
      · rintro ⟨x, y, hx, hy, hxy⟩
        refine ⟨(x * (s a)⁻¹)⁻¹ * y * (s b)⁻¹, ?_, ?_⟩
        · simp [hx, hy, hs1]
        · have h := (hR (x * (s a)⁻¹)⁻¹ (by simp [hx, hs1]) x y).2 hxy
          convert h using 1 <;> group
      · rintro ⟨k, hk1, hk2⟩
        exact ⟨s a, k * s b, hs1 a, by simp [hk1, hs1], hk2⟩
    · intro a b u v hu hv
      have h := hR u⁻¹ (by simp [hu]) (u * s a) (v * s b)
      constructor
      · intro hr
        refine ⟨by simp [hu, hv], ?_⟩
        have h2 := h.2 hr
        convert h2 using 1 <;> group
      · rintro ⟨_, hr⟩
        apply h.1
        convert hr using 1 <;> group
  · intro a b
    unfold lee
    constructor
    · intro h
      have h1 := (hL0 _).1 h
      have h2 := hs1 (a⁻¹ * b)
      rw [h1, map_one] at h2
      exact inv_mul_eq_one.mp h2.symm
    · rintro rfl
      rw [inv_mul_cancel, hs_one]
      exact (hL0 1).2 rfl
  · intro a b
    unfold lee
    apply le_antisymm
    · have h := hinvle (b⁻¹ * a)
      rwa [mul_inv_rev, inv_inv] at h
    · have h := hinvle (a⁻¹ * b)
      rwa [mul_inv_rev, inv_inv] at h
  · intro a b c
    unfold lee
    have h := hmin (s (a⁻¹ * b) * s (b⁻¹ * c))
    rw [map_mul, hs1, hs1] at h
    have e : a⁻¹ * b * (b⁻¹ * c) = a⁻¹ * c := by group
    rw [e] at h
    exact h.trans (hLmul _ _)
  · intro t ht1 htmin
    funext a b
    unfold lee
    apply le_antisymm
    · have h := htmin (s (a⁻¹ * b))
      rwa [hs1] at h
    · have h := hmin (t (a⁻¹ * b))
      rwa [ht1] at h
