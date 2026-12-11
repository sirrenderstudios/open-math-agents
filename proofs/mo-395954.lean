-- Upstream: statements/mo-395954.lean (declaration OMA.S_mo_395954.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_395954
import Mathlib

open OMA.S_mo_395954

lemma mo395954_amgm (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    27 * (x * y * z) ≤ (x + y + z) ^ 3 ∧ (27 * (x * y * z) = (x + y + z) ^ 3 → x = y ∧ y = z) := by
  have key : (x + y + z) ^ 3 - 27 * (x * y * z) =
      (x + y + z) * ((x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2) / 2 +
        3 * (x * (y - z) ^ 2 + y * (z - x) ^ 2 + z * (x - y) ^ 2) := by ring
  have t1 : 0 ≤ (x + y + z) * ((x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2) / 2 := by positivity
  have t2 : 0 ≤ x * (y - z) ^ 2 := by positivity
  have t3 : 0 ≤ y * (z - x) ^ 2 := by positivity
  have t4 : 0 ≤ z * (x - y) ^ 2 := by positivity
  refine ⟨by linarith, fun h => ?_⟩
  have a2 : x * (y - z) ^ 2 = 0 := le_antisymm (by linarith) t2
  have a3 : y * (z - x) ^ 2 = 0 := le_antisymm (by linarith) t3
  have a4 : z * (x - y) ^ 2 = 0 := le_antisymm (by linarith) t4
  have b2 : (y - z) ^ 2 = 0 := (mul_eq_zero.mp a2).resolve_left hx.ne'
  have b4 : (x - y) ^ 2 = 0 := (mul_eq_zero.mp a4).resolve_left hz.ne'
  have c2 : y - z = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp b2
  have c4 : x - y = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp b4
  exact ⟨by linarith, by linarith⟩

lemma mo395954_box : ∀ a b c A : ℝ, 0 < a → 0 < b → 0 < c → 0 < A → boxSurface a b c ≤ A →
      (boxVolume a b c) ^ 2 ≤ (A / 6) ^ 3 ∧
      ((boxVolume a b c) ^ 2 = (A / 6) ^ 3 ↔
        a = Real.sqrt (A / 6) ∧ b = Real.sqrt (A / 6) ∧ c = Real.sqrt (A / 6)) := by
  intro a b c A ha hb hc hA h
  unfold boxSurface boxVolume at *
  have hx : 0 < a * b := mul_pos ha hb
  have hy : 0 < b * c := mul_pos hb hc
  have hz : 0 < c * a := mul_pos hc ha
  obtain ⟨hm1, hm2⟩ := mo395954_amgm (a * b) (b * c) (c * a) hx hy hz
  have hV : (a * b * c) ^ 2 = (a * b) * (b * c) * (c * a) := by ring
  set m : ℝ := (a * b + b * c + c * a) / 3 with hm
  have hm0 : 0 ≤ m := by positivity
  have hmA : m ≤ A / 6 := by rw [hm]; linarith
  have hm3 : (a * b) * (b * c) * (c * a) ≤ m ^ 3 := by
    rw [hm]; nlinarith [hm1]
  have hm3A : m ^ 3 ≤ (A / 6) ^ 3 := pow_le_pow_left₀ hm0 hmA 3
  refine ⟨by rw [hV]; linarith, ⟨fun heq => ?_, fun ⟨h1, h2, h3⟩ => ?_⟩⟩
  · have e1 : (a * b) * (b * c) * (c * a) = m ^ 3 := by rw [hV] at heq; linarith
    have e2 : m ^ 3 = (A / 6) ^ 3 := by linarith
    have hmeq : m = A / 6 := (pow_left_inj₀ hm0 (by positivity) (by norm_num)).mp e2
    have e3 : 27 * ((a * b) * (b * c) * (c * a)) = (a * b + b * c + c * a) ^ 3 := by
      rw [e1, hm]; ring
    obtain ⟨q1, q2⟩ := hm2 e3
    have hbc : b = c := by
      have : a * b = a * c := by nlinarith [q1, q2]
      exact mul_left_cancel₀ ha.ne' this
    have hab : a = c := by
      have : b * a = b * c := by nlinarith [q1, q2]
      exact mul_left_cancel₀ hb.ne' this
    have hsq : a ^ 2 = A / 6 := by
      rw [← hmeq, hm]; subst hbc; subst hab; ring
    have hs : a = Real.sqrt (A / 6) := by rw [← hsq, Real.sqrt_sq ha.le]
    refine ⟨hs, ?_, ?_⟩
    · rw [hbc, ← hab]; exact hs
    · rw [← hab]; exact hs
  · have hsq : Real.sqrt (A / 6) ^ 2 = A / 6 := Real.sq_sqrt (by positivity)
    rw [h1, h2, h3]
    calc (Real.sqrt (A / 6) * Real.sqrt (A / 6) * Real.sqrt (A / 6)) ^ 2
        = (Real.sqrt (A / 6) ^ 2) ^ 3 := by ring
      _ = (A / 6) ^ 3 := by rw [hsq]

lemma mo395954_net : (2 * Real.sqrt 2) ^ 2 = 8 ∧
      (∀ x y : ℝ, inCubeNet x y → inTiltedSquare x y) ∧
      (∀ u v : ℝ, |u| ≤ 1 / 2 → |v| ≤ 1 / 2 →
        inCubeNet (2 - u) v ∨
        inCubeNet (-2 - u) v ∨
        inCubeNet u (2 - v) ∨
        inCubeNet u (-2 - v)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  · intro x y hxy
    unfold inCubeNet at hxy
    unfold inTiltedSquare
    rcases hxy with ⟨h1, h2⟩ | (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) | (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) <;> linarith
  · intro u v hu hv
    obtain ⟨hu1, hu2⟩ := abs_le.mp hu
    obtain ⟨hv1, hv2⟩ := abs_le.mp hv
    have au := abs_nonneg u
    have av := abs_nonneg v
    have cover : |v| ≤ u ∨ |v| ≤ -u ∨ |u| ≤ v ∨ |u| ≤ -v := by
      rcases le_total 0 u with h0 | h0 <;> rcases le_total 0 v with h1 | h1
      · rw [abs_of_nonneg h0, abs_of_nonneg h1]; rcases le_total v u with h2 | h2
        · exact Or.inl h2
        · exact Or.inr (Or.inr (Or.inl h2))
      · rw [abs_of_nonneg h0, abs_of_nonpos h1]; rcases le_total (-v) u with h2 | h2
        · exact Or.inl h2
        · exact Or.inr (Or.inr (Or.inr h2))
      · rw [abs_of_nonpos h0, abs_of_nonneg h1]; rcases le_total (-u) v with h2 | h2
        · exact Or.inr (Or.inr (Or.inl h2))
        · exact Or.inr (Or.inl h2)
      · rw [abs_of_nonpos h0, abs_of_nonpos h1]; rcases le_total (-v) (-u) with h2 | h2
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (Or.inr h2))
    unfold inCubeNet
    rcases cover with h | h | h | h
    · have e : |2 - u| = 2 - u := abs_of_nonneg (by linarith)
      left
      right; right; left
      refine ⟨?_, ?_, ?_⟩ <;> rw [e] <;> linarith
    · have e : |-2 - u| = 2 + u := by
        rw [show -2 - u = -(2 + u) by ring, abs_neg]; exact abs_of_nonneg (by linarith)
      right; left
      right; right; left
      refine ⟨?_, ?_, ?_⟩ <;> rw [e] <;> linarith
    · have e : |2 - v| = 2 - v := abs_of_nonneg (by linarith)
      right; right; left
      right; right; right
      refine ⟨?_, ?_, ?_⟩ <;> rw [e] <;> linarith
    · have e : |-2 - v| = 2 + v := by
        rw [show -2 - v = -(2 + v) by ring, abs_neg]; exact abs_of_nonneg (by linarith)
      right; right; right
      right; right; right
      refine ⟨?_, ?_, ?_⟩ <;> rw [e] <;> linarith

lemma mo395954_strip1 : ∀ a b c ε : ℝ, 0 < a → 0 < b → 0 < c → 0 < ε →
        ∃ (w : ℝ) (N M : ℕ), 0 < w ∧ 1 ≤ N ∧ 1 ≤ M ∧
          c ≤ (N : ℝ) * w ∧ a ≤ (M : ℝ) * w ∧
          stripWrapArea a b w N M < boxSurface a b c + ε := by
  intro a b c ε ha hb hc hε
  have hK : 0 < 4 * (a + b) + 4 := by positivity
  set w : ℝ := min 1 (ε / (4 * (a + b) + 4)) with hwdef
  have hw : 0 < w := lt_min one_pos (div_pos hε hK)
  have hw1 : w ≤ 1 := min_le_left _ _
  have hw2 : w ≤ ε / (4 * (a + b) + 4) := min_le_right _ _
  have hw3 : w * (4 * (a + b) + 4) ≤ ε := (le_div_iff₀ hK).mp hw2
  have hN1 : c ≤ ((⌈c / w⌉₊ : ℕ) : ℝ) * w := by
    have := Nat.le_ceil (c / w)
    exact (div_le_iff₀ hw).mp this
  have hM1 : a ≤ ((⌈a / w⌉₊ : ℕ) : ℝ) * w := by
    have := Nat.le_ceil (a / w)
    exact (div_le_iff₀ hw).mp this
  have hN2 : ((⌈c / w⌉₊ : ℕ) : ℝ) * w < c + w := by
    have h := Nat.ceil_lt_add_one (div_nonneg hc.le hw.le)
    have h2 := mul_lt_mul_of_pos_right h hw
    have e : (c / w + 1) * w = c + w := by field_simp
    linarith
  have hM2 : ((⌈a / w⌉₊ : ℕ) : ℝ) * w < a + w := by
    have h := Nat.ceil_lt_add_one (div_nonneg ha.le hw.le)
    have h2 := mul_lt_mul_of_pos_right h hw
    have e : (a / w + 1) * w = a + w := by field_simp
    linarith
  refine ⟨w, ⌈c / w⌉₊, ⌈a / w⌉₊, hw, Nat.ceil_pos.mpr (div_pos hc hw), Nat.ceil_pos.mpr (div_pos ha hw), hN1, hM1, ?_⟩
  unfold stripWrapArea boxSurface
  set N : ℝ := ((⌈c / w⌉₊ : ℕ) : ℝ)
  set M : ℝ := ((⌈a / w⌉₊ : ℕ) : ℝ)
  have e : M * (b * w + w ^ 2) = (M * w) * (b + w) := by ring
  have f1 : 2 * (a + b) * (N * w) ≤ 2 * (a + b) * (c + w) :=
    mul_le_mul_of_nonneg_left hN2.le (by positivity)
  have f2 : (M * w) * (b + w) ≤ (a + w) * (b + w) :=
    mul_le_mul_of_nonneg_right hM2.le (by positivity)
  have f3 : w ^ 2 ≤ w := by nlinarith
  rw [e]
  nlinarith [f1, f2, f3, hw3, hw]

lemma mo395954_strip2 : ∀ A ε : ℝ, 0 < A → 0 < ε →
        ∃ (s w : ℝ) (N M : ℕ), 0 < s ∧ 0 < w ∧ 1 ≤ N ∧ 1 ≤ M ∧
          s ≤ (N : ℝ) * w ∧ s ≤ (M : ℝ) * w ∧
          stripWrapArea s s w N M ≤ A ∧
          (A / 6) * Real.sqrt (A / 6) - ε < boxVolume s s s := by
  intro A ε hA hε
  have hA6 : 0 < A / 6 := by positivity
  set r : ℝ := Real.sqrt (A / 6) with hr
  have hr0 : 0 < r := Real.sqrt_pos.mpr hA6
  have hr2 : r ^ 2 = A / 6 := Real.sq_sqrt hA6.le
  have hK : 0 < 3 * r ^ 2 + 1 := by positivity
  set δ : ℝ := min (r / 2) (ε / (3 * r ^ 2 + 1)) with hδ
  have hδ0 : 0 < δ := lt_min (by positivity) (div_pos hε hK)
  have hδ1 : δ ≤ r / 2 := min_le_left _ _
  have hδ3 : δ * (3 * r ^ 2 + 1) ≤ ε := (le_div_iff₀ hK).mp (min_le_right _ _)
  have hs0 : 0 < r - δ := by linarith
  have hw0 : 0 < δ / 2 := by positivity
  set s : ℝ := r - δ with hs
  set w : ℝ := δ / 2 with hw
  have hN1 : s ≤ ((⌈s / w⌉₊ : ℕ) : ℝ) * w := (div_le_iff₀ hw0).mp (Nat.le_ceil (s / w))
  have hN2 : ((⌈s / w⌉₊ : ℕ) : ℝ) * w < s + w := by
    have h := Nat.ceil_lt_add_one (div_nonneg hs0.le hw0.le)
    have h2 := mul_lt_mul_of_pos_right h hw0
    have e : (s / w + 1) * w = s + w := by field_simp
    linarith
  refine ⟨s, w, ⌈s / w⌉₊, ⌈s / w⌉₊, hs0, hw0, Nat.ceil_pos.mpr (div_pos hs0 hw0), Nat.ceil_pos.mpr (div_pos hs0 hw0), hN1, hN1, ?_, ?_⟩
  · unfold stripWrapArea
    set N : ℝ := ((⌈s / w⌉₊ : ℕ) : ℝ)
    have e : N * (s * w + w ^ 2) = (N * w) * (s + w) := by ring
    have f1 : 2 * (s + s) * (N * w) ≤ 2 * (s + s) * (s + w) :=
      mul_le_mul_of_nonneg_left hN2.le (by positivity)
    have f2 : (N * w) * (s + w) ≤ (s + w) * (s + w) :=
      mul_le_mul_of_nonneg_right hN2.le (by positivity)
    rw [e]
    have hA' : A = 6 * r ^ 2 := by linarith
    have key : 6 * s ^ 2 + 8 * s * w + 2 * w ^ 2 ≤ 6 * r ^ 2 := by
      rw [hs, hw]; nlinarith [mul_nonneg hδ0.le (sub_nonneg.2 hδ1), hδ0, hr0]
    rw [hA']
    nlinarith [f1, f2, key]
  · unfold boxVolume
    rw [← hr2]
    have hcub : r ^ 3 - ε < s ^ 3 := by
      simp only [hs]
      nlinarith [hδ3, mul_pos hδ0 hr0, sq_nonneg δ, mul_pos hδ0 hδ0, mul_pos (mul_pos hδ0 hδ0) hr0]
    nlinarith [hcub]

lemma mo395954_hd (a b c : ℝ) : heronArea a b c =
    Real.sqrt ((a + b + c) / 2 * ((a + b + c) / 2 - a) * ((a + b + c) / 2 - b) * ((a + b + c) / 2 - c)) := rfl

lemma mo395954_ir (a b c : ℝ) : inradius a b c = heronArea a b c / ((a + b + c) / 2) := rfl

lemma mo395954_tri_pos (a b c : ℝ) (h : IsTriangle a b c) :
    0 < (a + b + c) / 2 ∧ 0 < (a + b + c) / 2 - a ∧ 0 < (a + b + c) / 2 - b ∧ 0 < (a + b + c) / 2 - c := by
  obtain ⟨ha, hb, hc, h1, h2, h3⟩ := h
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

lemma mo395954_incenter : ∀ a b c d_a d_b d_c : ℝ, IsTriangle a b c →
      0 ≤ d_a → 0 ≤ d_b → 0 ≤ d_c →
      a * d_a + b * d_b + c * d_c = 2 * heronArea a b c →
      min d_a (min d_b d_c) ≤ inradius a b c ∧
      (min d_a (min d_b d_c) = inradius a b c ↔
        d_a = inradius a b c ∧ d_b = inradius a b c ∧ d_c = inradius a b c) := by
  intro a b c da db dc ht hda hdb hdc hsum
  obtain ⟨hs, hx, hy, hz⟩ := mo395954_tri_pos a b c ht
  obtain ⟨ha, hb, hc, -, -, -⟩ := ht
  set S : ℝ := (a + b + c) / 2 with hS
  set Δ : ℝ := heronArea a b c with hΔ
  have hr : inradius a b c = Δ / S := rfl
  have hrS : inradius a b c * S = Δ := by rw [hr]; field_simp
  set r : ℝ := inradius a b c
  set m : ℝ := min da (min db dc) with hm
  have hma : m ≤ da := min_le_left _ _
  have hmb : m ≤ db := (min_le_right _ _).trans (min_le_left _ _)
  have hmc : m ≤ dc := (min_le_right _ _).trans (min_le_right _ _)
  have h1 : (a + b + c) * m ≤ 2 * Δ := by
    nlinarith [mul_nonneg ha.le (sub_nonneg.2 hma), mul_nonneg hb.le (sub_nonneg.2 hmb), mul_nonneg hc.le (sub_nonneg.2 hmc)]
  have hle : m ≤ r := by
    by_contra hcon
    replace hcon := not_le.mp hcon
    nlinarith [mul_lt_mul_of_pos_left hcon hs]
  refine ⟨hle, ⟨fun heq => ?_, fun ⟨e1, e2, e3⟩ => ?_⟩⟩
  · have ea : r ≤ da := heq ▸ hma
    have eb : r ≤ db := heq ▸ hmb
    have ec : r ≤ dc := heq ▸ hmc
    have t1 : 0 ≤ a * (da - r) := mul_nonneg ha.le (sub_nonneg.2 ea)
    have t2 : 0 ≤ b * (db - r) := mul_nonneg hb.le (sub_nonneg.2 eb)
    have t3 : 0 ≤ c * (dc - r) := mul_nonneg hc.le (sub_nonneg.2 ec)
    have tsum : a * (da - r) + b * (db - r) + c * (dc - r) = 0 := by nlinarith [hrS]
    have z1 : a * (da - r) = 0 := le_antisymm (by linarith) t1
    have z2 : b * (db - r) = 0 := le_antisymm (by linarith) t2
    have z3 : c * (dc - r) = 0 := le_antisymm (by linarith) t3
    refine ⟨?_, ?_, ?_⟩
    · have := (mul_eq_zero.mp z1).resolve_left ha.ne'; linarith
    · have := (mul_eq_zero.mp z2).resolve_left hb.ne'; linarith
    · have := (mul_eq_zero.mp z3).resolve_left hc.ne'; linarith
  · rw [hm, e1, e2, e3]; simp

lemma mo395954_gap1 (a b c : ℝ) (ht : IsTriangle a b c) :
    3 * Real.sqrt 3 * (inradius a b c) ^ 2 ≤ heronArea a b c ∧
      (3 * Real.sqrt 3 * (inradius a b c) ^ 2 = heronArea a b c ↔ a = b ∧ b = c) := by
  obtain ⟨hs, hx, hy, hz⟩ := mo395954_tri_pos a b c ht
  set S : ℝ := (a + b + c) / 2 with hS
  have hP : 0 < S * (S - a) * (S - b) * (S - c) := by positivity
  have hΔ : heronArea a b c = Real.sqrt (S * (S - a) * (S - b) * (S - c)) := mo395954_hd a b c
  set P : ℝ := S * (S - a) * (S - b) * (S - c) with hPdef
  set Δ : ℝ := heronArea a b c with hΔdef
  have hΔ0 : 0 < Δ := by rw [hΔ]; exact Real.sqrt_pos.mpr hP
  have hΔ2 : Δ ^ 2 = P := by rw [hΔ]; exact Real.sq_sqrt hP.le
  have hr : inradius a b c = Δ / S := rfl
  have ht3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have ht0 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  set t : ℝ := Real.sqrt 3
  -- x y z
  have hsum : (S - a) + (S - b) + (S - c) = S := by rw [hS]; ring
  obtain ⟨am1, am2⟩ := mo395954_amgm (S - a) (S - b) (S - c) hx hy hz
  rw [hsum] at am1 am2
  have hP2 : 27 * P ≤ S ^ 4 ↔ 27 * ((S - a) * (S - b) * (S - c)) ≤ S ^ 3 := by
    rw [hPdef]
    constructor
    · intro h; nlinarith [pow_pos hs 3, mul_pos hs hs]
    · intro h; nlinarith [pow_pos hs 3, mul_pos hs hs]
  have key : 3 * t * Δ ≤ S ^ 2 ∧ (3 * t * Δ = S ^ 2 ↔ 27 * ((S - a) * (S - b) * (S - c)) = S ^ 3) := by
    have e : (3 * t * Δ) ^ 2 = 27 * P := by
      rw [mul_pow, mul_pow, ht3, hΔ2]; ring
    have e2 : (S ^ 2) ^ 2 = S ^ 4 := by ring
    have n1 : 0 ≤ 3 * t * Δ := by positivity
    have n2 : 0 ≤ S ^ 2 := by positivity
    refine ⟨?_, ?_⟩
    · apply (sq_le_sq₀ n1 n2).mp
      rw [e, e2]
      exact (hP2.mpr am1)
    · constructor
      · intro h
        have h' : (3 * t * Δ) ^ 2 = (S ^ 2) ^ 2 := by rw [h]
        rw [e, e2] at h'
        rw [hPdef] at h'
        have : 27 * ((S - a) * (S - b) * (S - c)) * S = S ^ 3 * S := by nlinarith [h']
        exact mul_right_cancel₀ hs.ne' this
      · intro h
        have h' : (3 * t * Δ) ^ 2 = (S ^ 2) ^ 2 := by
          rw [e, e2, hPdef]
          have : 27 * (S * ((S - a) * (S - b) * (S - c))) = S ^ 4 := by
            have this : S * (27 * ((S - a) * (S - b) * (S - c))) = S * S ^ 3 := by rw [h]
            nlinarith [this]
          nlinarith [this]
        exact (sq_eq_sq₀ n1 n2).mp h'
  have hrr : 3 * t * (inradius a b c) ^ 2 = (3 * t * Δ) * Δ / S ^ 2 := by
    rw [hr]; field_simp
  refine ⟨?_, ?_⟩
  · rw [hrr, div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right key.1 hΔ0.le
    linarith
  · rw [hrr, div_eq_iff (by positivity)]
    constructor
    · intro h
      have h1 : 3 * t * Δ = S ^ 2 := by
        have : (3 * t * Δ) * Δ = S ^ 2 * Δ := by linarith
        exact mul_right_cancel₀ hΔ0.ne' this
      have h2 := am2 (key.2.mp h1)
      constructor <;> linarith [h2.1, h2.2]
    · rintro ⟨e1, e2⟩
      have h3 : 27 * ((S - a) * (S - b) * (S - c)) = S ^ 3 := by
        apply le_antisymm
        · exact am1
        · have hb : b = a := e1.symm
          have hc : c = a := by linarith
          have hSa : S = 3 * a / 2 := by rw [hS, hb, hc]; ring
          exact le_of_eq (by rw [hb, hc, hSa]; ring)
      have h1 := key.2.mpr h3
      rw [h1]
      ring

lemma mo395954_skinny : ∀ M : ℝ, 0 < M → ∃ a b c : ℝ, IsTriangle a b c ∧
      M * (inradius a b c) ^ 2 < heronArea a b c := by
  intro M hM
  refine ⟨M + 2, M + 2, 2, ⟨by linarith, by linarith, by norm_num, by linarith, by linarith, by linarith⟩, ?_⟩
  have hP : (M + 2 + (M + 2) + 2) / 2 * ((M + 2 + (M + 2) + 2) / 2 - (M + 2)) *
      ((M + 2 + (M + 2) + 2) / 2 - (M + 2)) * ((M + 2 + (M + 2) + 2) / 2 - 2) = (M + 3) * (M + 1) := by ring
  have hS' : (M + 2 + (M + 2) + 2) / 2 = M + 3 := by ring
  rw [mo395954_ir, mo395954_hd, hP, hS']
  have hP0 : 0 < (M + 3) * (M + 1) := by positivity
  have hΔ2 : Real.sqrt ((M + 3) * (M + 1)) ^ 2 = (M + 3) * (M + 1) := Real.sq_sqrt hP0.le
  have hΔM : M < Real.sqrt ((M + 3) * (M + 1)) := by
    rw [Real.lt_sqrt hM.le]; nlinarith
  rw [div_pow, hΔ2]
  have hq : (M + 3) * (M + 1) / (M + 3) ^ 2 < 1 := by
    rw [div_lt_one (by positivity)]; nlinarith
  nlinarith [mul_lt_mul_of_pos_left hq hM]

theorem OMA.solution : type_of% @OMA.S_mo_395954.main := by
  exact ⟨mo395954_box, mo395954_net, ⟨mo395954_strip1, mo395954_strip2⟩, mo395954_incenter, ⟨mo395954_gap1, mo395954_skinny⟩⟩
