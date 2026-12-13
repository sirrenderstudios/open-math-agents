-- Upstream: statements/mo-464723.lean (declaration OMA.S_mo_464723.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_464723
import Mathlib

open OMA.S_mo_464723

theorem OMA.solution : type_of% @OMA.S_mo_464723.main := by
  have P1 : ∀ v : Fin 2 → ℤ, IsPrimitive v →
      (∃ w₀ : Fin 2 → ℤ, IsAssociated v w₀) ∧
      (∀ w : Fin 2 → ℤ, IsAssociated v w → IsPrimitive w) ∧
      (∀ w₀ w : Fin 2 → ℤ, IsAssociated v w₀ →
        (IsAssociated v w ↔
          ∃ k : ℤ, w = w₀ + k • v ∨ w = -w₀ + k • v)) := by
    intro v hv
    obtain ⟨a, b, hab⟩ : ∃ a b, a * v 0 + b * v 1 = 1 := hv
    refine ⟨⟨![-b, a], ?_⟩, ?_, ?_⟩
    · have e : v 0 * (![-b, a] 1) - v 1 * (![-b, a] 0) = 1 := by
        simp
        linear_combination hab
      show |v 0 * (![-b, a] 1) - v 1 * (![-b, a] 0)| = 1
      rw [e]; exact abs_one
    · intro w hw
      have hw' : |v 0 * w 1 - v 1 * w 0| = 1 := hw
      rcases (abs_eq (zero_le_one)).1 hw' with h | h
      · exact ⟨-v 1, v 0, by linear_combination h⟩
      · exact ⟨v 1, -v 0, by linear_combination -h⟩
    · intro w₀ w hw₀
      have hw₀' : |v 0 * w₀ 1 - v 1 * w₀ 0| = 1 := hw₀
      constructor
      · intro hw
        have hw' : |v 0 * w 1 - v 1 * w 0| = 1 := hw
        rcases abs_eq_abs.1 (hw'.trans hw₀'.symm) with h | h
        · refine ⟨a * (w 0 - w₀ 0) + b * (w 1 - w₀ 1), Or.inl ?_⟩
          funext i
          revert i
          rw [Fin.forall_fin_two]
          constructor
          · simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
            linear_combination (-(w 0 - w₀ 0)) * hab - b * h
          · simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
            linear_combination (-(w 1 - w₀ 1)) * hab + a * h
        · refine ⟨a * (w 0 + w₀ 0) + b * (w 1 + w₀ 1), Or.inr ?_⟩
          funext i
          revert i
          rw [Fin.forall_fin_two]
          constructor
          · simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
            linear_combination (-(w 0 + w₀ 0)) * hab - b * h
          · simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
            linear_combination (-(w 1 + w₀ 1)) * hab + a * h
      · rintro ⟨k, hk | hk⟩
        · have e : v 0 * w 1 - v 1 * w 0 = v 0 * w₀ 1 - v 1 * w₀ 0 := by
            rw [hk]
            simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
            ring
          show |v 0 * w 1 - v 1 * w 0| = 1
          rw [e]; exact hw₀'
        · have e : v 0 * w 1 - v 1 * w 0 = -(v 0 * w₀ 1 - v 1 * w₀ 0) := by
            rw [hk]
            simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
            ring
          show |v 0 * w 1 - v 1 * w 0| = 1
          rw [e, abs_neg]; exact hw₀'
  have P3 : ∀ x y z : ℝ, 2 < x → 2 < y → 2 < z → x ^ 2 + y ^ 2 + z ^ 2 = x * y * z →
      (2 < x * z - y ∧ x ^ 2 + z ^ 2 + (x * z - y) ^ 2 = x * z * (x * z - y)) ∧
      (2 < x * y - z ∧ x ^ 2 + (x * y - z) ^ 2 + y ^ 2 = x * (x * y - z) * y) := by
    intro x y z hx hy hz h
    refine ⟨⟨?_, by linear_combination h⟩, ⟨?_, by linear_combination h⟩⟩
    · have hprod : (y - 2) * (x * z - y - 2) = (x - z) ^ 2 + 4 := by linear_combination -h
      by_contra hc
      push_neg at hc
      nlinarith [sq_nonneg (x - z), mul_nonneg (sub_pos.2 hy).le (sub_nonneg.2 hc)]
    · have hprod : (z - 2) * (x * y - z - 2) = (x - y) ^ 2 + 4 := by linear_combination -h
      by_contra hc
      push_neg at hc
      nlinarith [sq_nonneg (x - y), mul_nonneg (sub_pos.2 hz).le (sub_nonneg.2 hc)]
  refine ⟨P1, ?_, ?_, ?_⟩
  · intro N hN v hv
    obtain ⟨⟨w₁, hw₁⟩, hprim, hchar⟩ := P1 v hv
    have htoR_add : ∀ (w : Fin 2 → ℤ) (k : ℤ),
        toR2 (w + k • v) = toR2 w + (k : ℝ) • toR2 v := by
      intro w k; funext i; simp [toR2]
    have htoR_neg : ∀ w : Fin 2 → ℤ, toR2 (-w) = -toR2 w := by
      intro w; funext i; simp [toR2]
    have hV0 : toR2 v ≠ 0 := by
      intro h
      have h0 : v 0 = 0 := by
        have := congrFun h 0
        simpa [toR2] using this
      have h1 : v 1 = 0 := by
        have := congrFun h 1
        simpa [toR2] using this
      have hv' : IsCoprime (v 0) (v 1) := hv
      rw [h0, h1] at hv'
      exact not_isUnit_zero (isCoprime_zero_left.1 hv')
    have hNV : 0 < N (toR2 v) :=
      lt_of_le_of_ne (apply_nonneg N _) (fun h => hV0 (hN _ h.symm))
    have hlow : ∀ (W : Fin 2 → ℝ) (t : ℝ),
        |t| * N (toR2 v) - N W ≤ N (W + t • toR2 v) := by
      intro W t
      have e : t • toR2 v = (W + t • toR2 v) - W := by simp
      have h1 : N (t • toR2 v) ≤ N (W + t • toR2 v) + N W :=
        (congrArg N e).le.trans (map_sub_le_add N _ _)
      rw [map_smul_eq_mul, Real.norm_eq_abs] at h1
      linarith
    have hneg : ∀ (W : Fin 2 → ℝ) (t : ℝ),
        N (-W + t • toR2 v) = N (W + (-t) • toR2 v) := by
      intro W t
      rw [← map_neg_eq_map N (W + (-t) • toR2 v)]
      congr 1
      rw [neg_add, neg_smul, neg_neg]
    obtain ⟨K, hK⟩ := exists_nat_gt (2 * N (toR2 w₁) / N (toR2 v))
    have hK' : 2 * N (toR2 w₁) < K * N (toR2 v) := (div_lt_iff₀ hNV).1 hK
    obtain ⟨k₀, -, hmin⟩ := Finset.exists_min_image (Finset.Icc (-(K : ℤ)) K)
      (fun k : ℤ => N (toR2 w₁ + (k : ℝ) • toR2 v)) ⟨0, by simp⟩
    have hmin' : ∀ k : ℤ, N (toR2 w₁ + (k₀ : ℝ) • toR2 v) ≤ N (toR2 w₁ + (k : ℝ) • toR2 v) := by
      intro k
      by_cases hk : k ∈ Finset.Icc (-(K : ℤ)) K
      · exact hmin k hk
      · have h0 := hmin 0 (by simp)
        simp only [Int.cast_zero, zero_smul, add_zero] at h0
        have hk' : (K : ℝ) ≤ |(k : ℝ)| := by
          rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hk
          rcases hk with hk | hk
          · have h' : (k : ℝ) ≤ -(K : ℝ) := by exact_mod_cast hk.le
            rw [abs_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) K])]
            linarith
          · have h' : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.le
            exact h'.trans (le_abs_self _)
        have := hlow (toR2 w₁) (k : ℝ)
        nlinarith [mul_le_mul_of_nonneg_right hk' hNV.le]
    obtain ⟨w₀, hw₀def⟩ : ∃ w₀ : Fin 2 → ℤ, w₀ = w₁ + k₀ • v := ⟨_, rfl⟩
    have hw₀ : IsAssociated v w₀ := (hchar w₁ w₀ hw₁).2 ⟨k₀, Or.inl hw₀def⟩
    have hW₀ : toR2 w₀ = toR2 w₁ + (k₀ : ℝ) • toR2 v := by rw [hw₀def, htoR_add]
    have hglob : ∀ w : Fin 2 → ℤ, IsAssociated v w → N (toR2 w₀) ≤ N (toR2 w) := by
      intro w hw
      obtain ⟨k, hk | hk⟩ := (hchar w₁ w hw₁).1 hw
      · rw [hW₀, hk, htoR_add]; exact hmin' k
      · rw [hW₀, hk, htoR_add, htoR_neg, hneg]
        have := hmin' (-k)
        rwa [Int.cast_neg] at this
    have hassoc : ∀ k : ℤ, IsAssociated v (w₀ + k • v) :=
      fun k => (hchar w₀ _ hw₀).2 ⟨k, Or.inl rfl⟩
    refine ⟨w₀, hw₀, hglob, ?_, ?_, ?_⟩
    · have := hglob _ (hassoc 1)
      rwa [one_smul] at this
    · have := hglob _ (hassoc (-1))
      rwa [neg_smul, one_smul, ← sub_eq_add_neg] at this
    · have hf_lip : ∀ t s : ℝ, |N (toR2 w₀ + t • toR2 v) - N (toR2 w₀ + s • toR2 v)| ≤
          N (toR2 v) * |t - s| := by
        intro t s
        have e : (toR2 w₀ + t • toR2 v) - (toR2 w₀ + s • toR2 v) = (t - s) • toR2 v := by
          rw [sub_smul]; abel
        have := abs_sub_map_le_sub N (toR2 w₀ + t • toR2 v) (toR2 w₀ + s • toR2 v)
        rw [e, map_smul_eq_mul, Real.norm_eq_abs] at this
        rw [mul_comm]; exact this
      have hcont : Continuous (fun t : ℝ => N (toR2 w₀ + t • toR2 v)) := by
        have : LipschitzWith ⟨N (toR2 v), hNV.le⟩ (fun t : ℝ => N (toR2 w₀ + t • toR2 v)) :=
          LipschitzWith.of_dist_le_mul (fun t s => by
            rw [Real.dist_eq, Real.dist_eq]; exact hf_lip t s)
        exact this.continuous
      obtain ⟨R, hR⟩ : ∃ R : ℝ, R = 2 * N (toR2 w₀) / N (toR2 v) := ⟨_, rfl⟩
      have hR0 : 0 ≤ R := by
        rw [hR]; exact div_nonneg (mul_nonneg zero_le_two (apply_nonneg N _)) hNV.le
      obtain ⟨t₀, -, ht₀⟩ := isCompact_Icc.exists_isMinOn
        (Set.nonempty_Icc.2 (by linarith : -R ≤ R)) hcont.continuousOn
      have hmin0 : ∀ t : ℝ, N (toR2 w₀ + t₀ • toR2 v) ≤ N (toR2 w₀ + t • toR2 v) := by
        intro t
        by_cases ht : t ∈ Set.Icc (-R) R
        · exact isMinOn_iff.1 ht₀ t ht
        · have h0 : N (toR2 w₀ + t₀ • toR2 v) ≤ N (toR2 w₀ + (0 : ℝ) • toR2 v) :=
            isMinOn_iff.1 ht₀ 0 ⟨by linarith, hR0⟩
          rw [zero_smul, add_zero] at h0
          have habs : R < |t| := by
            rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
            rcases ht with ht | ht
            · rw [abs_of_neg (by linarith)]; linarith
            · exact ht.trans_le (le_abs_self _)
          have hRV : R * N (toR2 v) = 2 * N (toR2 w₀) := by
            rw [hR]; field_simp
          have := hlow (toR2 w₀) t
          nlinarith [mul_lt_mul_of_pos_right habs hNV]
      refine ⟨N (toR2 w₀ + t₀ • toR2 v), ?_, ⟨t₀, rfl⟩, ?_, ?_⟩
      · intro w hw t
        obtain ⟨k, hk | hk⟩ := (hchar w₀ w hw₀).1 hw
        · rw [hk, htoR_add, add_assoc, ← add_smul]; exact hmin0 _
        · rw [hk, htoR_add, htoR_neg, add_assoc, ← add_smul, hneg]; exact hmin0 _
      · have := hmin0 0
        rwa [zero_smul, add_zero] at this
      · have hk := hglob _ (hassoc (round t₀))
        rw [htoR_add] at hk
        have e : toR2 w₀ + ((round t₀ : ℤ) : ℝ) • toR2 v =
            (toR2 w₀ + t₀ • toR2 v) + (((round t₀ : ℤ) : ℝ) - t₀) • toR2 v := by
          rw [sub_smul]; abel
        have h1 : N (toR2 w₀ + ((round t₀ : ℤ) : ℝ) • toR2 v) ≤
            N (toR2 w₀ + t₀ • toR2 v) + N ((((round t₀ : ℤ) : ℝ) - t₀) • toR2 v) :=
          (congrArg N e).le.trans (map_add_le_add N _ _)
        rw [map_smul_eq_mul, Real.norm_eq_abs] at h1
        have h2 : |((round t₀ : ℤ) : ℝ) - t₀| ≤ 1 / 2 := by
          rw [abs_sub_comm]; exact abs_sub_round t₀
        nlinarith [mul_le_mul_of_nonneg_right h2 hNV.le]
  · intro x y z hx hy hz h
    obtain ⟨hA, hB⟩ := P3 x y z hx hy hz h
    have K : x ^ 2 * y ^ 2 - 4 * (x ^ 2 + y ^ 2) = (2 * z - x * y) ^ 2 := by
      linear_combination -4 * h
    refine ⟨hA, hB, ?_, ?_⟩
    · have e : 1 / x ^ 2 + 1 / y ^ 2 = (x ^ 2 + y ^ 2) / (x ^ 2 * y ^ 2) := by
        field_simp; ring
      rw [e, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [sq_nonneg (2 * z - x * y)]
    · intro l l' hl hl' hxl hyl
      have hs : 0 < Real.sinh (l / 2) := Real.sinh_pos_iff.2 (by linarith)
      have hs' : 0 < Real.sinh (l' / 2) := Real.sinh_pos_iff.2 (by linarith)
      have c1 := Real.cosh_sq (l / 2)
      have c2 := Real.cosh_sq (l' / 2)
      have hx2 : x ^ 2 = 4 * (Real.sinh (l / 2) ^ 2 + 1) := by rw [hxl, mul_pow, c1]; norm_num
      have hy2 : y ^ 2 = 4 * (Real.sinh (l' / 2) ^ 2 + 1) := by rw [hyl, mul_pow, c2]; norm_num
      have hK : 0 ≤ x ^ 2 * y ^ 2 - 4 * (x ^ 2 + y ^ 2) := by rw [K]; exact sq_nonneg _
      rw [hx2, hy2] at hK
      have hsq : 1 ≤ (Real.sinh (l / 2) * Real.sinh (l' / 2)) ^ 2 := by nlinarith
      by_contra hc
      push_neg at hc
      have hpos := mul_pos hs hs'
      nlinarith
  · intro x y z hx hy hz h
    have hR : ∀ n : ℤ, vietaOrbit x y z (n + 1) = vietaStep x (vietaOrbit x y z n) := by
      intro n
      match n with
      | Int.ofNat k =>
        show (vietaStep x)^[k + 1] (y, z) = vietaStep x ((vietaStep x)^[k] (y, z))
        exact Function.iterate_succ_apply' _ _ _
      | Int.negSucc 0 =>
        show (y, z) = vietaStep x (vietaPrev x (y, z))
        simp [vietaStep, vietaPrev]
      | Int.negSucc (j + 1) =>
        show (vietaPrev x)^[j + 1] (y, z) = vietaStep x ((vietaPrev x)^[j + 1 + 1] (y, z))
        rw [Function.iterate_succ_apply' (vietaPrev x) (j + 1)]
        generalize (vietaPrev x)^[j + 1] (y, z) = q
        obtain ⟨q1, q2⟩ := q
        simp [vietaStep, vietaPrev]
    have hP : ∀ n : ℤ, 2 < (vietaOrbit x y z n).1 ∧ 2 < (vietaOrbit x y z n).2 ∧
        x ^ 2 + (vietaOrbit x y z n).1 ^ 2 + (vietaOrbit x y z n).2 ^ 2 =
          x * (vietaOrbit x y z n).1 * (vietaOrbit x y z n).2 := by
      intro n
      induction n using Int.induction_on with
      | zero => exact ⟨hy, hz, h⟩
      | succ i ih =>
        rw [hR]
        obtain ⟨h1, h2, h3⟩ := ih
        obtain ⟨⟨hA1, hA2⟩, _⟩ := P3 x _ _ hx h1 h2 h3
        exact ⟨h2, hA1, by simp only [vietaStep]; linear_combination hA2⟩
      | pred i ih =>
        have hs := hR (-(i : ℤ) - 1)
        rw [sub_add_cancel] at hs
        rw [hs] at ih
        obtain ⟨h1, h2, h3⟩ := ih
        simp only [vietaStep] at h1 h2 h3
        generalize vietaOrbit x y z (-(i : ℤ) - 1) = r at h1 h2 h3 ⊢
        obtain ⟨r1, r2⟩ := r
        simp only at h1 h2 h3 ⊢
        obtain ⟨_, hB1, hB2⟩ := P3 x _ _ hx h1 h2 h3
        have e : x * r2 - (x * r2 - r1) = r1 := by ring
        rw [e] at hB1 hB2
        exact ⟨hB1, h1, by linear_combination hB2⟩
    obtain ⟨a, ha⟩ : ∃ a : ℤ → ℝ, ∀ n, a n = (vietaOrbit x y z n).1 := ⟨_, fun _ => rfl⟩
    have hrec : ∀ n : ℤ, a (n + 1 + 1) = x * a (n + 1) - a n := by
      intro n
      simp only [ha]
      rw [hR (n + 1), hR n]
      simp [vietaStep]
    have hpos : ∀ n : ℤ, 2 < a n := fun n => by rw [ha]; exact (hP n).1
    obtain ⟨d, hd⟩ : ∃ d : ℤ → ℝ, ∀ n, d n = a (n + 1) - a n := ⟨_, fun _ => rfl⟩
    obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = 2 * (x - 2) := ⟨_, rfl⟩
    have hc : 0 < c := by rw [hcdef]; linarith
    have hstep : ∀ n : ℤ, d n + c ≤ d (n + 1) := by
      intro n
      rw [hd, hd, hrec n, hcdef]
      nlinarith [hpos (n + 1)]
    have hmono : StrictMono d := strictMono_int_of_lt_succ (fun n => by linarith [hstep n])
    have hup : ∀ m : ℕ, d 0 + m * c ≤ d m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have := hstep (m : ℤ)
        simp only [Nat.cast_succ]
        linarith
    have hdown : ∀ m : ℕ, d (-(m : ℤ)) ≤ d 0 - m * c := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have := hstep (-((m : ℤ) + 1))
        have e : -((m : ℤ) + 1) + 1 = -(m : ℤ) := by ring
        rw [e] at this
        simp only [Nat.cast_succ]
        linarith
    have glob : ∀ n₀ : ℤ, 0 ≤ d n₀ → d (n₀ - 1) ≤ 0 → ∀ n, a n₀ ≤ a n := by
      intro n₀ h1 h2
      have hR' : ∀ m : ℕ, a n₀ ≤ a (n₀ + m) := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          have hdm : 0 ≤ d (n₀ + m) := le_trans h1 (hmono.monotone (by omega))
          rw [hd] at hdm
          have e : n₀ + ((m + 1 : ℕ) : ℤ) = n₀ + m + 1 := by push_cast; ring
          rw [e]; linarith
      have hL : ∀ m : ℕ, a n₀ ≤ a (n₀ - m) := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          have hdm : d (n₀ - m - 1) ≤ 0 := le_trans (hmono.monotone (by omega)) h2
          rw [hd] at hdm
          have e1 : n₀ - (m : ℤ) - 1 + 1 = n₀ - m := by ring
          have e2 : n₀ - ((m + 1 : ℕ) : ℤ) = n₀ - m - 1 := by push_cast; ring
          rw [e1] at hdm
          rw [e2]; linarith
      intro n
      rcases le_total n₀ n with hn | hn
      · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hn)
        have e : n = n₀ + m := by omega
        rw [e]; exact hR' m
      · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hn)
        have e : n = n₀ - m := by omega
        rw [e]; exact hL m
    refine ⟨hP, ?_, ?_⟩
    · obtain ⟨m1, hm1⟩ := exists_nat_gt (-d 0 / c)
      obtain ⟨m2, hm2⟩ := exists_nat_gt (d 0 / c)
      rw [div_lt_iff₀ hc] at hm1 hm2
      have hP1 : 0 ≤ d (m1 : ℤ) := by linarith [hup m1]
      have hP2 : d (-(m2 : ℤ)) < 0 := by linarith [hdown m2]
      obtain ⟨n₀, hn₀, hleast⟩ := Int.exists_least_of_bdd (P := fun n => 0 ≤ d n)
        ⟨-(m2 : ℤ), fun z hz => by
          by_contra hlt
          push_neg at hlt
          have := hmono hlt
          linarith⟩ ⟨(m1 : ℤ), hP1⟩
      have hprev : d (n₀ - 1) < 0 := by
        by_contra hge
        push_neg at hge
        have := hleast (n₀ - 1) hge
        omega
      refine ⟨n₀, fun n => ?_⟩
      simp only [← ha]
      exact glob n₀ hn₀ hprev.le n
    · intro n₀
      simp only [← ha]
      constructor
      · rintro ⟨h1, h2⟩
        refine glob n₀ ?_ ?_
        · rw [hd]; linarith
        · rw [hd, sub_add_cancel]; linarith
      · intro hall
        exact ⟨hall _, hall _⟩
