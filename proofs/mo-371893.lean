-- Upstream: statements/mo-371893.lean (declaration OMA.S_mo_371893.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_371893
import Mathlib

open OMA.S_mo_371893

namespace OMA.P_mo_371893

theorem inv_neg {G : Type} [Group G] {V : Type} [AddCommGroup V] (act : G → V → V)
    (h1 : ∀ v, act 1 v = v)
    (hmul : ∀ g h v, act (g * h) v = act g (act h v))
    (hadd : ∀ g v w, act g (v + w) = act g v + act g w)
    (hfree : ∀ g v, act g v = v → g = 1 ∨ v = 0)
    (g : G) (hg : g * g = 1) (hg1 : g ≠ 1) (v : V) : act g v = -v := by
  have : act g (v + act g v) = v + act g v := by
    rw [hadd, ← hmul, hg, h1, add_comm]
  rcases hfree g _ this with h | h
  · exact absurd h hg1
  · exact eq_neg_of_add_eq_zero_right h

theorem quat_assoc {K : Type} [CommRing K] (p q r : K × K × K × K) :
    quatMul (quatMul p q) r = quatMul p (quatMul q r) := by
  obtain ⟨a, b, c, d⟩ := p
  obtain ⟨e, f, g, h⟩ := q
  obtain ⟨i, j, k, l⟩ := r
  simp only [quatMul, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring, by ring⟩

theorem sq4_zero {K : Type} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    {a b c d : K} (h : a * a + b * b + c * c + d * d = 0) : a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have ha : a * a = 0 := by nlinarith [mul_self_nonneg a, mul_self_nonneg b, mul_self_nonneg c, mul_self_nonneg d]
  have hb : b * b = 0 := by nlinarith [mul_self_nonneg a, mul_self_nonneg b, mul_self_nonneg c, mul_self_nonneg d]
  have hc : c * c = 0 := by nlinarith [mul_self_nonneg a, mul_self_nonneg b, mul_self_nonneg c, mul_self_nonneg d]
  have hd : d * d = 0 := by nlinarith [mul_self_nonneg a, mul_self_nonneg b, mul_self_nonneg c, mul_self_nonneg d]
  exact ⟨mul_self_eq_zero.mp ha, mul_self_eq_zero.mp hb, mul_self_eq_zero.mp hc,
    mul_self_eq_zero.mp hd⟩

end OMA.P_mo_371893

open OMA.P_mo_371893 in
theorem OMA.solution : type_of% @OMA.S_mo_371893.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro G _ V _ act h1 hmul hadd hfree hV
    have key := inv_neg act h1 hmul hadd hfree
    have uniq : ∀ g₁ g₂ : G, g₁ * g₁ = 1 → g₁ ≠ 1 → g₂ * g₂ = 1 → g₂ ≠ 1 → g₁ = g₂ := by
      intro g₁ g₂ e1 n1 e2 n2
      obtain ⟨v, hv⟩ := hV
      have : act (g₁ * g₂) v = v := by
        rw [hmul, key g₂ e2 n2, key g₁ e1 n1, neg_neg]
      rcases hfree _ _ this with h | h
      · have : g₂⁻¹ = g₂ := inv_eq_of_mul_eq_one_left e2
        rw [mul_eq_one_iff_eq_inv, this] at h
        exact h
      · exact absurd h hv
    refine ⟨key, uniq, ?_⟩
    intro g e n h
    apply uniq
    · rw [show h * g * h⁻¹ * (h * g * h⁻¹) = h * (g * g) * h⁻¹ by group, e]; group
    · intro hc
      apply n
      have : g = h⁻¹ * (h * g * h⁻¹) * h := by group
      rw [this, hc]; group
    · exact e
    · exact n
  · intro K _ _ _
    refine ⟨quat_assoc, ?_, ?_, ?_⟩
    · intro p q
      obtain ⟨a, b, c, d⟩ := p
      obtain ⟨e, f, g, h⟩ := q
      simp only [quatMul, quatNorm]
      ring
    · intro q x h
      obtain ⟨a, b, c, d⟩ := q
      obtain ⟨x1, x2, x3, x4⟩ := x
      simp only [quatMul, Prod.mk.injEq] at h
      obtain ⟨e1, e2, e3, e4⟩ := h
      have key : ((a - 1) * (a - 1) + b * b + c * c + d * d) *
          (x1 * x1 + x2 * x2 + x3 * x3 + x4 * x4) =
          (a * x1 - b * x2 - c * x3 - d * x4 - x1) * (a * x1 - b * x2 - c * x3 - d * x4 - x1) +
          (a * x2 + b * x1 + c * x4 - d * x3 - x2) * (a * x2 + b * x1 + c * x4 - d * x3 - x2) +
          (a * x3 - b * x4 + c * x1 + d * x2 - x3) * (a * x3 - b * x4 + c * x1 + d * x2 - x3) +
          (a * x4 + b * x3 - c * x2 + d * x1 - x4) * (a * x4 + b * x3 - c * x2 + d * x1 - x4) := by
        ring
      rw [sub_eq_zero.mpr e1, sub_eq_zero.mpr e2, sub_eq_zero.mpr e3, sub_eq_zero.mpr e4] at key
      simp only [mul_zero, add_zero] at key
      rcases mul_eq_zero.mp key with h | h
      · obtain ⟨h1, h2, h3, h4⟩ := sq4_zero h
        left
        rw [sub_eq_zero.mp h1, h2, h3, h4]
      · obtain ⟨h1, h2, h3, h4⟩ := sq4_zero h
        right
        rw [h1, h2, h3, h4]
    · intro q hq hne
      obtain ⟨a, b, c, d⟩ := q
      simp only [quatMul, Prod.mk.injEq] at hq
      obtain ⟨e1, e2, e3, e4⟩ := hq
      have ha : a ≠ 0 := by
        rintro rfl
        nlinarith [mul_self_nonneg b, mul_self_nonneg c, mul_self_nonneg d]
      have hb : b = 0 := by
        have : (2 * a) * b = 0 := by linear_combination e2
        rcases mul_eq_zero.mp this with h | h
        · exfalso; apply ha; nlinarith
        · exact h
      have hc : c = 0 := by
        have : (2 * a) * c = 0 := by linear_combination e3
        rcases mul_eq_zero.mp this with h | h
        · exfalso; apply ha; nlinarith
        · exact h
      have hd : d = 0 := by
        have : (2 * a) * d = 0 := by linear_combination e4
        rcases mul_eq_zero.mp this with h | h
        · exfalso; apply ha; nlinarith
        · exact h
      subst hb hc hd
      have : (a - 1) * (a + 1) = 0 := by linear_combination e1
      rcases mul_eq_zero.mp this with h | h
      · exact absurd (by rw [sub_eq_zero.mp h]) hne
      · rw [eq_neg_of_add_eq_zero_left h]
  · intro X φ φinv g hl hr
    have A : ∀ x, φ (g (φinv (φ x))) = φ x ↔ g x = x := by
      intro x
      rw [hl]
      constructor
      · intro h; have := congrArg φinv h; rwa [hl, hl] at this
      · intro h; rw [h]
    refine ⟨A, ?_, ?_⟩
    · constructor
      · intro H y hy
        apply H (φinv y)
        have := (A (φinv y)).mp
        rw [hr] at this
        exact this hy
      · intro H x hx
        apply H (φ x)
        exact (A x).mpr hx
    · intro y hy hc
      apply hy
      have := (A (φinv y)).mpr hc
      rw [hr] at this
      exact this
