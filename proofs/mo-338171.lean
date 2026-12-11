-- Upstream: statements/mo-338171.lean (declaration OMA.S_mo_338171.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_338171
import Mathlib

open OMA.S_mo_338171

namespace SB338171

lemma ne12 {K : Type} [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) : (12 : K) ≠ 0 := by
  have := mul_ne_zero (pow_ne_zero 2 h2) h3
  norm_num at this
  exact this

lemma ne216 {K : Type} [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) : (216 : K) ≠ 0 := by
  have := mul_ne_zero (pow_ne_zero 3 h2) (pow_ne_zero 3 h3)
  norm_num at this
  exact this

lemma ne1728 {K : Type} [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) : (1728 : K) ≠ 0 := by
  have := mul_ne_zero (pow_ne_zero 6 h2) (pow_ne_zero 3 h3)
  norm_num at this
  exact this

lemma caseI {K L : Type} [Field K] [Field L] (ι : K →+* L) (g2 g3 : K) (μ : L) (hμ : μ ≠ 0)
    (hg2 : g2 ≠ 0) (hg3 : g3 ≠ 0) :
    (μ⁻¹ ^ 4 * ι g2 ∈ Set.range ι ∧ μ⁻¹ ^ 6 * ι g3 ∈ Set.range ι) ↔ μ ^ 2 ∈ Set.range ι := by
  have hG2 : ι g2 ≠ 0 := (map_ne_zero ι).mpr hg2
  have hG3 : ι g3 ≠ 0 := (map_ne_zero ι).mpr hg3
  constructor
  · rintro ⟨⟨k1, hk1⟩, ⟨k2, hk2⟩⟩
    refine ⟨k1 * g3 / (k2 * g2), ?_⟩
    rw [map_div₀, map_mul, map_mul, hk1, hk2]
    field_simp
  · rintro ⟨k, hk⟩
    refine ⟨⟨g2 / k ^ 2, ?_⟩, ⟨g3 / k ^ 3, ?_⟩⟩
    · rw [map_div₀, map_pow, hk]
      field_simp
    · rw [map_div₀, map_pow, hk]
      field_simp

lemma single {K L : Type} [Field K] [Field L] (ι : K →+* L) (g : K) (μ : L) (hμ : μ ≠ 0)
    (hg : g ≠ 0) (n : ℕ) : μ⁻¹ ^ n * ι g ∈ Set.range ι ↔ μ ^ n ∈ Set.range ι := by
  have hG : ι g ≠ 0 := (map_ne_zero ι).mpr hg
  have hμn : μ ^ n ≠ 0 := pow_ne_zero _ hμ
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨g / k, ?_⟩
    rw [map_div₀, hk, inv_pow]
    field_simp
  · rintro ⟨k, hk⟩
    refine ⟨g / k, ?_⟩
    rw [map_div₀, hk, inv_pow]
    field_simp

lemma g2W0 {K : Type} [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    eisensteinG2 (⟨0, 0, 0, 3, 2⟩ : OMA.S_mo_338171.WeierstrassCurve K) = -(2 ^ 2 * 3) := by
  rw [eisensteinG2, div_eq_iff (ne12 h2 h3)]
  simp only [invC4, invB2, invB4]
  ring

lemma g3W0 {K : Type} [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    eisensteinG3 (⟨0, 0, 0, 3, 2⟩ : OMA.S_mo_338171.WeierstrassCurve K) = -(2 ^ 3) := by
  rw [eisensteinG3, div_eq_iff (ne216 h2 h3)]
  simp only [invC6, invB2, invB4, invB6]
  ring

lemma discW0 {K : Type} [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    weierstrassDisc (⟨0, 0, 0, 3, 2⟩ : OMA.S_mo_338171.WeierstrassCurve K) = -(2 ^ 7 * 3 ^ 3) := by
  rw [weierstrassDisc, div_eq_iff (ne1728 h2 h3)]
  simp only [invC4, invC6, invB2, invB4, invB6]
  ring

end SB338171

theorem OMA.solution : type_of% @OMA.S_mo_338171.main := by
  refine ⟨?_, ?_⟩
  · intro K _ h2 h3 W
    have h12 := SB338171.ne12 h2 h3
    have h216 := SB338171.ne216 h2 h3
    have h1728 := SB338171.ne1728 h2 h3
    refine ⟨fun x y => ?_, ?_, fun u r s t hu => ⟨fun x' y' => ?_, ?_, ?_, ?_⟩⟩
    · simp only [evalWeierstrass, eisensteinG2, eisensteinG3, invB2, invC4, invC6, invB4, invB6]
      field_simp
      ring
    · simp only [weierstrassDisc, eisensteinG2, eisensteinG3]
      field_simp
      ring
    · simp only [evalWeierstrass, transformCurve]
      field_simp
      ring
    · simp only [eisensteinG2, invC4, invB2, invB4, transformCurve]
      field_simp
      ring
    · simp only [eisensteinG3, invC6, invB2, invB4, invB6, transformCurve]
      field_simp
      ring
    · simp only [weierstrassDisc, invC4, invC6, invB2, invB4, invB6, transformCurve]
      field_simp
      ring
  · intro K L _ _ ι h2 h3
    refine ⟨fun W lam hlam => ⟨⟨lam⁻¹ ^ 4 * eisensteinG2 W, by simp⟩,
      ⟨lam⁻¹ ^ 6 * eisensteinG3 W, by simp⟩⟩, ?_, ?_, ?_⟩
    · intro ω₁ ω₂ a b c d hdet
      ext z
      simp only [LatticeSpan, Set.mem_setOf_eq]
      constructor
      · rintro ⟨m, n, rfl⟩
        exact ⟨m * a + n * c, m * b + n * d, by push_cast; ring⟩
      · rintro ⟨p, q, rfl⟩
        rcases hdet with h | h
        · have hL : (a : L) * d - b * c = 1 := by
            have := congrArg (Int.cast : ℤ → L) h
            push_cast at this
            exact this
          exact ⟨p * d - q * c, q * a - p * b, by
            push_cast
            linear_combination (-((p : L) * ω₁ + (q : L) * ω₂)) * hL⟩
        · have hL : (a : L) * d - b * c = -1 := by
            have := congrArg (Int.cast : ℤ → L) h
            push_cast at this
            exact this
          exact ⟨-(p * d - q * c), -(q * a - p * b), by
            push_cast
            linear_combination ((p : L) * ω₁ + (q : L) * ω₂) * hL⟩
    · intro W μ hμ
      refine ⟨fun hg2 hg3 => SB338171.caseI ι _ _ μ hμ hg2 hg3, fun hg2 hg3 => ?_,
        fun hg2 hg3 => ?_⟩
      · rw [hg2, ← SB338171.single ι _ μ hμ hg3 6]
        exact ⟨fun h => h.2, fun h => ⟨⟨0, by simp⟩, h⟩⟩
      · rw [hg3, ← SB338171.single ι _ μ hμ hg2 4]
        exact ⟨fun h => h.1, fun h => ⟨h, ⟨0, by simp⟩⟩⟩
    · intro μ hμ hμ2
      have hg2 : eisensteinG2 (⟨0, 0, 0, 3, 2⟩ : OMA.S_mo_338171.WeierstrassCurve K) ≠ 0 := by
        rw [SB338171.g2W0 h2 h3]
        exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ h2) h3)
      have hg3 : eisensteinG3 (⟨0, 0, 0, 3, 2⟩ : OMA.S_mo_338171.WeierstrassCurve K) ≠ 0 := by
        rw [SB338171.g3W0 h2 h3]
        exact neg_ne_zero.mpr (pow_ne_zero _ h2)
      refine ⟨⟨0, 0, 0, 3, 2⟩, ?_, fun h => hμ2 ((SB338171.caseI ι _ _ μ hμ hg2 hg3).mp h)⟩
      rw [SB338171.discW0 h2 h3]
      exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h3))
