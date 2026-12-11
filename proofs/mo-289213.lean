-- Upstream: statements/mo-289213.lean (declaration OMA.S_mo_289213.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_289213
import Mathlib

open OMA.S_mo_289213

namespace SB289213

lemma qext {K : Type*} {d : K} {z w : QuadExt K d} (h1 : z.re = w.re) (h2 : z.im = w.im) :
    z = w := by
  cases z
  cases w
  simp_all

lemma fwd {K : Type*} [Field K] {d : K} (h2 : (2 : K) ≠ 0) (P : K × K × K) (z : QuadExt K d)
    (hz : z.im ≠ 0) (hP : ProjEq P (phiAff z)) : ∃ y : K, y ≠ 0 ∧ discForm P = d * y ^ 2 := by
  obtain ⟨c, hc, he⟩ := hP
  obtain ⟨X, Y, Z⟩ := P
  simp only [phiAff, qNorm, qTrace, Prod.mk.injEq] at he
  obtain ⟨h1, h2', h3⟩ := he
  have key : c ^ 2 * (Y ^ 2 - 4 * X * Z) = 4 * d * z.im ^ 2 := by
    linear_combination (-(c * Y + 2 * z.re)) * h2' + 4 * c * X * h3 + 4 * h1
  refine ⟨2 * z.im / c, div_ne_zero (mul_ne_zero h2 hz) hc, ?_⟩
  simp only [discForm]
  rw [div_pow, mul_div_assoc', eq_div_iff (pow_ne_zero 2 hc)]
  linear_combination key

lemma bwd {K : Type*} [Field K] {d : K} (h2 : (2 : K) ≠ 0) (P : K × K × K) (hZ : P.2.2 ≠ 0)
    (y : K) (hy : y ≠ 0) (hdisc : discForm P = d * y ^ 2) :
    ∃ z : QuadExt K d, z.im ≠ 0 ∧ ProjEq P (phiAff z) := by
  obtain ⟨X, Y, Z⟩ := P
  simp only [discForm] at hdisc
  simp only at hZ
  refine ⟨⟨Y / (2 * Z), y / (2 * Z)⟩, div_ne_zero hy (mul_ne_zero h2 hZ), Z⁻¹, inv_ne_zero hZ, ?_⟩
  simp only [phiAff, qNorm, qTrace, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · rw [div_pow, div_pow, mul_div_assoc', ← hdisc]
    field_simp
    ring
  · field_simp
  · field_simp

end SB289213

theorem OMA.solution : type_of% @OMA.S_mo_289213.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro K _ h2 d hd
    have hd0 : d ≠ 0 := fun h => hd 0 (by rw [h]; ring)
    have h4 : (4 : K) ≠ 0 := by
      have := mul_ne_zero h2 h2
      norm_num at this
      exact this
    refine ⟨fun z => ?_, fun z1 z2 => ?_, fun z => ?_, fun P hZ =>
      ⟨fun ⟨z, hz, hP⟩ => SB289213.fwd h2 P z hz hP,
       fun ⟨y, hy, hdisc⟩ => SB289213.bwd h2 P hZ y hy hdisc⟩⟩
    · simp [phiAff, qNorm, qTrace, qConj]
    · constructor
      · intro h
        simp only [phiAff, qNorm, qTrace, Prod.mk.injEq] at h
        obtain ⟨hn, ht, -⟩ := h
        have hre : z1.re = z2.re := mul_left_cancel₀ h2 ht
        have hd2 : d * (z2.im ^ 2 - z1.im ^ 2) = 0 := by
          linear_combination hn - (z1.re + z2.re) * hre
        have him : (z2.im - z1.im) * (z2.im + z1.im) = 0 := by
          have := (mul_eq_zero.mp hd2).resolve_left hd0
          linear_combination this
        rcases mul_eq_zero.mp him with h | h
        · left
          exact SB289213.qext hre.symm (by linear_combination h)
        · right
          refine SB289213.qext ?_ ?_
          · show z2.re = z1.re
            exact hre.symm
          · show z2.im = -z1.im
            linear_combination h
      · rintro (rfl | rfl)
        · rfl
        · simp [phiAff, qNorm, qTrace, qConj]
    · have e : discForm (phiAff z) = 4 * d * z.im ^ 2 := by
        simp only [discForm, phiAff, qNorm, qTrace]
        ring
      refine ⟨e, ?_⟩
      rw [e]
      constructor
      · intro h
        rcases mul_eq_zero.mp h with h | h
        · exact absurd h (mul_ne_zero h4 hd0)
        · exact pow_eq_zero_iff (by norm_num) |>.mp h
      · intro h
        rw [h]
        ring
  · intro K _ h2 d
    refine ⟨fun p q z => ⟨?_, ?_⟩, fun p q hpq => ⟨?_, ?_, fun α β γ h1 h2' => ?_⟩,
      fun α β γ => ⟨?_, ?_⟩⟩
    · simp only [shuffledExpr, secantLine, phiAff, qNorm, qTrace, qAdd, qMul, qSub, qConj, qOfBase]
      ring
    · simp only [shuffledExpr, qAdd, qMul, qSub, qConj, qOfBase]
      ring
    · simp only [secantLine, phiAff, qNorm, qTrace, qOfBase]
      ring
    · simp only [secantLine, phiAff, qNorm, qTrace, qOfBase]
      ring
    · simp only [phiAff, qNorm, qTrace, qOfBase] at h1 h2'
      have hk : α * (p + q) + 2 * β = 0 := by
        have : (p - q) * (α * (p + q) + 2 * β) = 0 := by
          linear_combination h1 - h2'
        exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hpq)
      have e2 : (2 : K) * (α / 2) = α := mul_div_cancel₀ α h2
      refine ⟨α / 2, e2.symm, ?_, ?_⟩
      · apply mul_left_cancel₀ h2
        linear_combination hk + (p + q) * e2
      · linear_combination h1 - p * hk - p * q * e2
    · simp [phiHom, qNorm, qAdd, qMul, qConj, qOfBase]
    · intro hα z
      subst hα
      simp only [phiAff, qTrace]
      ring
  · intro K _ d a b c e
    refine ⟨fun u v => ?_, fun P => ?_⟩
    · simp only [phiHom, mobiusAct, pgl3Act, qNorm, qAdd, qSmul, qMul, qConj, Prod.mk.injEq]
      refine ⟨?_, ?_, ?_⟩ <;> ring
    · obtain ⟨X, Y, Z⟩ := P
      simp only [discForm, pgl3Act]
      ring
  · rintro K _ h2 d1 d2 - - hsep P ⟨⟨z1, hz1, hP1⟩, ⟨z2, hz2, hP2⟩⟩
    obtain ⟨y1, hy1, e1⟩ := SB289213.fwd h2 P z1 hz1 hP1
    obtain ⟨y2, hy2, e2⟩ := SB289213.fwd h2 P z2 hz2 hP2
    apply hsep (y1 / y2)
    rw [div_pow, div_mul_eq_mul_div, div_eq_iff (pow_ne_zero 2 hy2)]
    linear_combination e2 - e1
  · refine ⟨fun s hs => ?_, fun s hs => ?_, ?_, ?_, ?_⟩
    · nlinarith [sq_nonneg s]
    · nlinarith [sq_nonneg s]
    · simp only [discForm]
      norm_num
    · refine ⟨⟨0, 1 / 2⟩, by norm_num, 1 / 2, by norm_num, ?_⟩
      simp only [phiAff, qNorm, qTrace, Prod.mk.injEq]
      norm_num
    · rintro ⟨z, hz, hP⟩
      obtain ⟨y, hy, e⟩ := SB289213.fwd (by norm_num) _ z hz hP
      simp only [discForm] at e
      have ht : (y / 2) ^ 2 = 2 := by linear_combination (1 / 4 : ℚ) * e
      apply irrational_sqrt_two
      refine ⟨|y / 2|, ?_⟩
      rw [Rat.cast_abs, ← Real.sqrt_sq_eq_abs]
      congr 1
      exact_mod_cast ht
