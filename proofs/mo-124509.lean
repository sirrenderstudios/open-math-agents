import OMAStatements.S_mo_124509

/-!
Proof of all eight conjuncts.

* Randomized actions: `A` is bounded, so integrable and in `L²`; nonnegative variance
  gives `(E A)² ≤ E A²`, and `A + A² ≤ 3/4` pointwise gives `E A + E A² ≤ 1`.
* For admissible `(p, q)`, `alive` is nonnegative and the telescoping identity
  `∑_{k<n} (goodMass k + badMass k) = 1 - alive n` holds. So `goodMass` and `badMass`
  are summable with `success + ∑ badMass ≤ 1`. If `success > 0`, some `goodMass k > 0`,
  so `alive k > 0` and `p k > 0`, hence `badMass k ≥ alive k * p k ^ 2 > 0` and
  `success < 1`.
* For a constant action `a`, `alive n = (1 - a - a²)^n`, so the success probability is
  `a / (a + a²) = 1 / (1 + a)`; taking `a = min (1/2) (ε/2)` gives `ε`-optimality,
  which together with the strict bound gives the supremum `1`.
* `stationarySuccess 0 = 0` and `bellmanAtOptimum a = 1 - a²`.
-/

namespace OMA.S_mo_124509_proof

open MeasureTheory OMA.S_mo_124509

theorem alive_nonneg {p q : ℕ → ℝ} (h : Admissible p q) : ∀ n, 0 ≤ alive p q n := by
  intro n
  induction n with
  | zero => simp [alive]
  | succ n ih =>
    simp only [alive]
    exact mul_nonneg ih (by linarith [(h n).2.2.1])

theorem tele (p q : ℕ → ℝ) : ∀ n,
    ∑ k ∈ Finset.range n, (goodMass p q k + badMass p q k) = 1 - alive p q n := by
  intro n
  induction n with
  | zero => simp [alive]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [goodMass, badMass, alive]
    ring

theorem part2 (p q : ℕ → ℝ) (h : Admissible p q) :
    Summable (goodMass p q) ∧ success p q < 1 := by
  have hal := alive_nonneg h
  have hg0 : ∀ n, 0 ≤ goodMass p q n := fun n => mul_nonneg (hal n) (h n).1
  have hb0 : ∀ n, 0 ≤ badMass p q n := fun n => mul_nonneg (hal n) (h n).2.1
  have hsum : ∀ n, ∑ k ∈ Finset.range n, (goodMass p q k + badMass p q k) ≤ 1 := by
    intro n; rw [tele]; linarith [hal n]
  have hgs : Summable (goodMass p q) := by
    refine summable_of_sum_range_le hg0 (c := 1) fun n => le_trans ?_ (hsum n)
    exact Finset.sum_le_sum fun k _ => le_add_of_nonneg_right (hb0 k)
  have hbs : Summable (badMass p q) := by
    refine summable_of_sum_range_le hb0 (c := 1) fun n => le_trans ?_ (hsum n)
    exact Finset.sum_le_sum fun k _ => le_add_of_nonneg_left (hg0 k)
  have htot : ∑' n, (goodMass p q n + badMass p q n) ≤ 1 :=
    Real.tsum_le_of_sum_range_le (fun n => add_nonneg (hg0 n) (hb0 n)) hsum
  rw [hgs.tsum_add hbs] at htot
  refine ⟨hgs, ?_⟩
  by_cases hs : success p q ≤ 0
  · linarith
  · have hk : ∃ k, 0 < goodMass p q k := by
      by_contra hk
      apply hs
      exact tsum_nonpos fun k => not_lt.mp fun hlt => hk ⟨k, hlt⟩
    obtain ⟨k, hk⟩ := hk
    have ha : 0 < alive p q k := lt_of_le_of_ne (hal k) (fun h0 => by
      rw [goodMass, ← h0, zero_mul] at hk; exact lt_irrefl _ hk)
    have hp : 0 < p k := lt_of_le_of_ne (h k).1 (fun h0 => by
      rw [goodMass, ← h0, mul_zero] at hk; exact lt_irrefl _ hk)
    have hbk : 0 < badMass p q k :=
      mul_pos ha (lt_of_lt_of_le (pow_pos hp 2) (h k).2.2.2)
    have hle : badMass p q k ≤ ∑' n, badMass p q n := hbs.le_tsum k fun j _ => hb0 j
    have : success p q = ∑' n, goodMass p q n := rfl
    linarith

theorem part3 (a : ℝ) (h0 : 0 ≤ a) (h1 : a ≤ 1 / 2) :
    Admissible (fun _ => a) (fun _ => a ^ 2) := by
  intro _
  refine ⟨h0, sq_nonneg a, ?_, le_refl _⟩
  show a + a ^ 2 ≤ 1
  nlinarith

theorem alive_const (a : ℝ) : ∀ n,
    alive (fun _ => a) (fun _ => a ^ 2) n = (1 - a - a ^ 2) ^ n := by
  intro n
  induction n with
  | zero => simp [alive]
  | succ n ih => rw [alive, ih, pow_succ (1 - a - a ^ 2) n]

theorem part4 (a : ℝ) (h0 : 0 < a) (h1 : a ≤ 1 / 2) : stationarySuccess a = 1 / (1 + a) := by
  have e : stationarySuccess a = ∑' n, (1 - a - a ^ 2) ^ n * a := by
    simp only [stationarySuccess, success, goodMass, alive_const]
  rw [e, tsum_mul_right, tsum_geometric_of_lt_one (by nlinarith) (by nlinarith)]
  have hne : (1 - (1 - a - a ^ 2)) = a * (1 + a) := by ring
  rw [hne]
  field_simp

theorem part5 (ε : ℝ) (hε : 0 < ε) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1 / 2 ∧ 1 - ε < stationarySuccess a := by
  refine ⟨min (1 / 2) (ε / 2), lt_min (by norm_num) (by linarith), min_le_left _ _, ?_⟩
  have ha0 : 0 < min (1 / 2) (ε / 2) := lt_min (by norm_num) (by linarith)
  have hae : min (1 / 2) (ε / 2) ≤ ε / 2 := min_le_right _ _
  rw [part4 _ ha0 (min_le_left _ _), lt_div_iff₀ (by linarith)]
  nlinarith

end OMA.S_mo_124509_proof

open OMA.S_mo_124509 OMA.S_mo_124509_proof MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_124509.main := by
  refine ⟨?_, part2, part3, part4, part5, ?_, ?_, ?_⟩
  · intro Ω _ μ _ A hA hIcc
    have hint1 : Integrable A μ := Integrable.of_mem_Icc 0 (1 / 2) hA hIcc
    have hint2 : Integrable (fun ω => A ω ^ 2) μ :=
      Integrable.of_mem_Icc 0 (1 / 4) (hA.pow_const 2)
        (hIcc.mono fun ω h => ⟨by positivity, by nlinarith [h.1, h.2]⟩)
    have hL2 : MemLp A 2 μ := MemLp.of_bound hA.aestronglyMeasurable (1 / 2)
      (hIcc.mono fun ω h => by
        rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [h.1, h.2])
    have hv := ProbabilityTheory.variance_nonneg A μ
    rw [ProbabilityTheory.variance_eq_sub hL2] at hv
    simp only [Pi.pow_apply] at hv
    have hadd : ∫ ω, A ω ∂μ + ∫ ω, A ω ^ 2 ∂μ ≤ 1 := by
      rw [← integral_add hint1 hint2]
      calc ∫ ω, (A ω + A ω ^ 2) ∂μ ≤ ∫ _ω, (1 : ℝ) ∂μ :=
            integral_mono_ae (hint1.add hint2) (integrable_const 1)
              (hIcc.mono fun ω h => by nlinarith [h.1, h.2])
        _ = 1 := by simp
    intro _
    refine ⟨integral_nonneg_of_ae (hIcc.mono fun ω h => h.1),
      integral_nonneg fun ω => sq_nonneg _, hadd, ?_⟩
    show (∫ ω, A ω ∂μ) ^ 2 ≤ ∫ ω, A ω ^ 2 ∂μ
    linarith
  · refine ⟨?_, ?_⟩
    · rintro s ⟨p, q, hpq, rfl⟩
      exact (part2 p q hpq).2.le
    · intro b hb
      by_contra hlt
      have hb1 : b < 1 := lt_of_not_ge hlt
      obtain ⟨a, ha0, ha1, hs⟩ := part5 (1 - b) (by linarith)
      have : stationarySuccess a ≤ b :=
        hb ⟨fun _ => a, fun _ => a ^ 2, part3 a ha0.le ha1, rfl⟩
      linarith
  · simp [stationarySuccess, success, goodMass]
  · intro a
    have e : bellmanAtOptimum a = 1 - a ^ 2 := by simp only [bellmanAtOptimum]; ring
    rw [e]
    refine ⟨by nlinarith [sq_nonneg a], ?_⟩
    constructor
    · intro h
      have : a ^ 2 = 0 := by linarith
      exact pow_eq_zero_iff (two_ne_zero) |>.mp this
    · rintro rfl; norm_num
