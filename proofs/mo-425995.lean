-- Upstream: statements/mo-425995.lean (declaration OMA.S_mo_425995.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_425995
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib

namespace OMA.S_mo_425995

theorem ratio_eq {K : Type} [Field K] (u v a b : K) (huv : u ≠ v) (hav : a - v ≠ 0) (hbv : b - v ≠ 0)
    (h : (a - u) / (a - v) = (b - u) / (b - v)) : a = b := by
  rw [div_eq_div_iff hav hbv] at h
  have : (a - b) * (u - v) = 0 := by linear_combination h
  rcases mul_eq_zero.mp this with h1 | h1
  · exact sub_eq_zero.mp h1
  · exact absurd (sub_eq_zero.mp h1) huv

theorem part1 : ∀ (K : Type) [Field K] (u v : K), u ≠ v →
      (∀ p : P1MinusTwo u v, nodalAbelMap u v p ≠ 0) ∧
      (∀ p q : P1MinusTwo u v, nodalAbelMap u v p = nodalAbelMap u v q → p = q) ∧
      (∀ z : K, z ≠ 0 →
        (z = 1 → nodalAbelMap u v none = z) ∧
        (z ≠ 1 →
          nodalAbelInvVal u v z ≠ u ∧
          nodalAbelInvVal u v z ≠ v ∧
          (nodalAbelInvVal u v z - u) / (nodalAbelInvVal u v z - v) = z)) ∧
      (∀ (a b c : K), a ≠ u → a ≠ v → b ≠ u → b ≠ v → c ≠ 0 →
        (c * ((u - a) / (u - b)) = c * ((v - a) / (v - b)) ↔ a = b)) ∧
      (∀ (t1 t2 : K), t1 ≠ v → t2 ≠ v → t1 ≠ t2 →
        ((t1 - u) / (t1 - v) - (t2 - u) / (t2 - v)) / (t1 - t2) =
          (u - v) / ((t1 - v) * (t2 - v)) ∧
        (u - v) / ((t1 - v) * (t2 - v)) ≠ 0) := by
  intro K _ u v huv
  have huv' : u - v ≠ 0 := sub_ne_zero.mpr huv
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro (_ | ⟨a, hau, hav⟩)
    · simp [nodalAbelMap]
    · simp only [nodalAbelMap]
      exact div_ne_zero (sub_ne_zero.mpr hau) (sub_ne_zero.mpr hav)
  · have one_ne : ∀ a : K, a ≠ v → (a - u) / (a - v) ≠ 1 := by
      intro a hav h
      rw [div_eq_one_iff_eq (sub_ne_zero.mpr hav)] at h
      exact huv (by linear_combination -h)
    rintro (_ | ⟨a, hau, hav⟩) (_ | ⟨b, hbu, hbv⟩) h
    · rfl
    · simp only [nodalAbelMap] at h
      exact absurd h.symm (one_ne b hbv)
    · simp only [nodalAbelMap] at h
      exact absurd h (one_ne a hav)
    · simp only [nodalAbelMap] at h
      have := ratio_eq u v a b huv (sub_ne_zero.mpr hav) (sub_ne_zero.mpr hbv) h
      subst this
      rfl
  · intro z hz
    refine ⟨fun h => by simp [nodalAbelMap, h], fun h1 => ?_⟩
    have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr h1
    have ew : nodalAbelInvVal u v z - u = z * (v - u) / (z - 1) := by
      simp only [nodalAbelInvVal]; field_simp; ring
    have ev : nodalAbelInvVal u v z - v = (v - u) / (z - 1) := by
      simp only [nodalAbelInvVal]; field_simp; ring
    have hvu : v - u ≠ 0 := sub_ne_zero.mpr (Ne.symm huv)
    refine ⟨fun h => ?_, fun h => ?_, ?_⟩
    · have : nodalAbelInvVal u v z - u = 0 := sub_eq_zero.mpr h
      rw [ew] at this
      exact div_ne_zero (mul_ne_zero hz hvu) hz1 this
    · have : nodalAbelInvVal u v z - v = 0 := sub_eq_zero.mpr h
      rw [ev] at this
      exact div_ne_zero hvu hz1 this
    · rw [ew, ev]
      field_simp
  · intro a b c hau hav hbu hbv hc
    have hub : u - b ≠ 0 := sub_ne_zero.mpr (Ne.symm hbu)
    have hvb : v - b ≠ 0 := sub_ne_zero.mpr (Ne.symm hbv)
    constructor
    · intro h
      have h' := mul_left_cancel₀ hc h
      rw [div_eq_div_iff hub hvb] at h'
      have : (a - b) * (u - v) = 0 := by linear_combination h'
      rcases mul_eq_zero.mp this with h1 | h1
      · exact sub_eq_zero.mp h1
      · exact absurd (sub_eq_zero.mp h1) huv
    · rintro rfl
      rw [div_self hub, div_self hvb]
  · intro t1 t2 h1 h2 h12
    have a1 : t1 - v ≠ 0 := sub_ne_zero.mpr h1
    have a2 : t2 - v ≠ 0 := sub_ne_zero.mpr h2
    have a12 : t1 - t2 ≠ 0 := sub_ne_zero.mpr h12
    refine ⟨?_, div_ne_zero huv' (mul_ne_zero a1 a2)⟩
    field_simp
    ring

theorem part2 : ∀ (K : Type) [Field K], (2 : K) ≠ 0 →
      (∀ t : K, OnNodalCubic (nodalCubicNorm t)) ∧
      (∀ t : K, nodalCubicNorm t = (0, 0) ↔ t = 1 ∨ t = -1) ∧
      (∀ p : K × K, OnNodalCubic p → p ≠ (0, 0) →
        p.1 ≠ 0 ∧ nodalCubicNorm (p.2 / p.1) = p) ∧
      (∀ p : K × K, OnNodalCubic p → p ≠ (0, 0) →
        p.2 + p.1 ≠ 0 ∧
        nodalCubicAbel p ≠ 0 ∧
        nodalCubicAbel p ≠ 1 ∧
        nodalCubicAbelInv (nodalCubicAbel p) = p) ∧
      (∀ z : K, z ≠ 0 → z ≠ 1 →
        OnNodalCubic (nodalCubicAbelInv z) ∧
        nodalCubicAbelInv z ≠ (0, 0) ∧
        nodalCubicAbel (nodalCubicAbelInv z) = z) := by
  intro K _ h2
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  have p1ne : ∀ p : K × K, OnNodalCubic p → p ≠ (0, 0) → p.1 ≠ 0 := by
    rintro ⟨x, y⟩ hp hne hx
    simp only at hx
    simp only [OnNodalCubic] at hp
    rw [hx] at hp
    have : y = 0 := by
      have : y ^ 2 = 0 := by rw [hp]; ring
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
    exact hne (by rw [hx, this])
  refine ⟨fun t => ?_, fun t => ?_, fun p hp hne => ?_, fun p hp hne => ?_, fun z hz hz1 => ?_⟩
  · simp only [OnNodalCubic, nodalCubicNorm]; ring
  · simp only [nodalCubicNorm, Prod.mk.injEq]
    constructor
    · rintro ⟨h, _⟩
      have : (t - 1) * (t + 1) = 0 := by linear_combination h
      rcases mul_eq_zero.mp this with h' | h'
      · left; linear_combination h'
      · right; linear_combination h'
    · rintro (rfl | rfl) <;> norm_num
  · have hx := p1ne p hp hne
    refine ⟨hx, ?_⟩
    obtain ⟨x, y⟩ := p
    simp only [OnNodalCubic] at hp hx
    simp only [nodalCubicNorm, Prod.mk.injEq]
    constructor
    · field_simp
      linear_combination hp
    · field_simp
      linear_combination y * hp
  · have hx := p1ne p hp hne
    obtain ⟨x, y⟩ := p
    simp only [OnNodalCubic] at hp hx
    have hyx : y + x ≠ 0 := by
      intro h
      have hy : y = -x := by linear_combination h
      rw [hy] at hp
      have : x ^ 3 = 0 := by linear_combination -hp
      exact hx (pow_eq_zero_iff (n := 3) (by norm_num) |>.mp this)
    have hymx : y - x ≠ 0 := by
      intro h
      have hy : y = x := by linear_combination h
      rw [hy] at hp
      have : x ^ 3 = 0 := by linear_combination -hp
      exact hx (pow_eq_zero_iff (n := 3) (by norm_num) |>.mp this)
    have h1z : 1 - (y - x) / (y + x) = 2 * x / (y + x) := by
      field_simp; ring
    refine ⟨hyx, div_ne_zero hymx hyx, ?_, ?_⟩
    · intro h
      simp only [nodalCubicAbel] at h
      rw [div_eq_one_iff_eq hyx] at h
      have : 2 * x = 0 := by linear_combination -h
      exact hx ((mul_eq_zero.mp this).resolve_left h2)
    · simp only [nodalCubicAbelInv, nodalCubicAbel, h1z, Prod.mk.injEq]
      constructor
      · field_simp
        linear_combination (4 : K) * hp
      · field_simp
        linear_combination (8 : K) * y * hp
  · have hz1' : 1 - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz1)
    refine ⟨?_, ?_, ?_⟩
    · simp only [OnNodalCubic, nodalCubicAbelInv]
      field_simp
      ring
    · intro h
      have := congrArg Prod.fst h
      simp only [nodalCubicAbelInv] at this
      exact div_ne_zero (mul_ne_zero h4 hz) (pow_ne_zero 2 hz1') this
    · simp only [nodalCubicAbel, nodalCubicAbelInv]
      have e1 : 4 * z * (1 + z) / (1 - z) ^ 3 - 4 * z / (1 - z) ^ 2 = 8 * z ^ 2 / (1 - z) ^ 3 := by
        field_simp; ring
      have e2 : 4 * z * (1 + z) / (1 - z) ^ 3 + 4 * z / (1 - z) ^ 2 = 8 * z / (1 - z) ^ 3 := by
        field_simp; ring
      have h8 : (8 : K) ≠ 0 := by
        have : (8 : K) = 4 * 2 := by norm_num
        rw [this]; exact mul_ne_zero h4 h2
      rw [e1, e2]
      field_simp

theorem part3 : ∀ (S J Jtilde : Type) (alpha : S → J) (alphaTilde : S → Jtilde) (proj : Jtilde → J),
      (∀ s : S, proj (alphaTilde s) = alpha s) →
      (∀ s1 s2 : S, alpha s1 = alpha s2 → s1 = s2) →
      ∀ s1 s2 : S, alphaTilde s1 = alphaTilde s2 → s1 = s2 := by
  intro S J Jt alpha at' proj hp hinj s1 s2 h
  apply hinj
  rw [← hp, ← hp, h]

theorem part4 : ∀ (K : Type) [Field K], (2 : K) ≠ 0 →
      ∀ x y z : K, FermatQuarticSing x y z → x = 0 ∧ y = 0 ∧ z = 0 := by
  intro K _ h2 x y z ⟨hx, hy, hz⟩
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  refine ⟨?_, ?_, ?_⟩
  · exact pow_eq_zero_iff (n := 3) (by norm_num) |>.mp ((mul_eq_zero.mp hx).resolve_left h4)
  · exact pow_eq_zero_iff (n := 3) (by norm_num) |>.mp ((mul_eq_zero.mp hy).resolve_left h4)
  · exact pow_eq_zero_iff (n := 3) (by norm_num) |>.mp ((mul_eq_zero.mp hz).resolve_left h4)

theorem part5 : ∀ x y z : Int, OnFermatQuartic x y z → x = 0 ∧ y = 0 ∧ z = 0 := by
  intro x y z h
  simp only [OnFermatQuartic] at h
  have hx : x ^ 4 = 0 := by nlinarith [pow_two_nonneg (x ^ 2), pow_two_nonneg (y ^ 2), pow_two_nonneg (z ^ 2)]
  have hy : y ^ 4 = 0 := by nlinarith [pow_two_nonneg (x ^ 2), pow_two_nonneg (y ^ 2), pow_two_nonneg (z ^ 2)]
  have hz : z ^ 4 = 0 := by nlinarith [pow_two_nonneg (x ^ 2), pow_two_nonneg (y ^ 2), pow_two_nonneg (z ^ 2)]
  exact ⟨pow_eq_zero_iff (n := 4) (by norm_num) |>.mp hx, pow_eq_zero_iff (n := 4) (by norm_num) |>.mp hy,
    pow_eq_zero_iff (n := 4) (by norm_num) |>.mp hz⟩

end OMA.S_mo_425995

open OMA.S_mo_425995 in
theorem OMA.solution : type_of% @OMA.S_mo_425995.main := ⟨part1, part2, part3, part4, part5⟩
