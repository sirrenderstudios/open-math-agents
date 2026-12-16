-- Upstream: statements/mo-107947.lean (declaration OMA.S_mo_107947.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_107947
import Mathlib

open OMA.S_mo_107947

namespace OMA.Aux_mo_107947

theorem sorted (d e f : ℕ) (hd : 1 ≤ d) (hde : d ≤ e) (hef : e ≤ f)
    (h : d * e + e * f + d * f < d * e * f) :
    42 * (d * e + e * f + d * f) ≤ 41 * (d * e * f) := by
  rcases (show d = 1 ∨ d = 2 ∨ d = 3 ∨ 4 ≤ d by omega) with rfl | rfl | rfl | h4
  · nlinarith
  · rcases (show e = 2 ∨ e = 3 ∨ e = 4 ∨ e = 5 ∨ 6 ≤ e by omega) with rfl | rfl | rfl | rfl | h6
    · omega
    · omega
    · omega
    · omega
    · nlinarith [Nat.mul_le_mul_right f h6, Nat.mul_le_mul_left e (h6.trans hef)]
  · rcases (show e = 3 ∨ 4 ≤ e by omega) with rfl | h4
    · omega
    · nlinarith [Nat.mul_le_mul_right f h4, Nat.mul_le_mul_left e (h4.trans hef)]
  · nlinarith [Nat.mul_le_mul h4 (le_refl (e * f)), Nat.mul_le_mul_left (d * e) (show 4 ≤ f by omega),
      Nat.mul_le_mul_left d (Nat.mul_le_mul_right f (show 4 ≤ e by omega))]

theorem gen (d e f : ℕ) (hd : 1 ≤ d) (he : 1 ≤ e) (hf : 1 ≤ f)
    (h : d * e + e * f + d * f < d * e * f) :
    42 * (d * e + e * f + d * f) ≤ 41 * (d * e * f) := by
  rcases le_total d e with h1 | h1 <;> rcases le_total e f with h2 | h2 <;>
    rcases le_total d f with h3 | h3
  · exact sorted d e f hd h1 h2 h
  · exact sorted d e f hd h1 h2 h
  · have := sorted d f e hd h3 h2 (by linarith); linarith
  · have := sorted f d e hf h3 h1 (by linarith); linarith
  · have := sorted e d f he h1 h3 (by linarith); linarith
  · have := sorted e f d he h2 h3 (by linarith); linarith
  · have := sorted f e d hf h2 h1 (by linarith); linarith
  · have := sorted f e d hf h2 h1 (by linarith); linarith

theorem alpha_le (d e f : ℕ) (hd : 0 < d) (he : 0 < e) (hf : 0 < f)
    (h : alpha d e f < 0) : alpha d e f ≤ -1 / 42 := by
  unfold alpha at *
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  have hf' : (0 : ℝ) < f := by exact_mod_cast hf
  have hp : (0 : ℝ) < d * e * f := by positivity
  have hrw : 1 / (d : ℝ) + 1 / e + 1 / f = (d * e + e * f + d * f) / (d * e * f) := by
    field_simp; ring
  rw [hrw] at h ⊢
  have key : (d : ℝ) * e + e * f + d * f < d * e * f := by
    have h' : ((d : ℝ) * e + e * f + d * f) / (d * e * f) < 1 := by linarith
    exact (div_lt_one hp).mp h'
  have keyN : d * e + e * f + d * f < d * e * f := by exact_mod_cast key
  have g := gen d e f hd he hf keyN
  have gR : 42 * ((d : ℝ) * e + e * f + d * f) ≤ 41 * (d * e * f) := by exact_mod_cast g
  have h2 : ((d : ℝ) * e + e * f + d * f) / (d * e * f) ≤ 41 / 42 := by
    rw [div_le_iff₀ hp]; linarith
  linarith

end OMA.Aux_mo_107947

open OMA.Aux_mo_107947 in
theorem OMA.solution : type_of% @OMA.S_mo_107947.main := by
  intro C hC
  set r : ℝ := (10 : ℝ) ^ (-1 / 546 : ℝ) with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hrpow : ∀ N : ℕ, r ^ N = (10 : ℝ) ^ (-(N : ℝ) / 546) := by
    intro N
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1; ring
  have hest0 : ∀ d e f k, 0 ≤ estimate C d e f k := by
    intro d e f k
    unfold estimate
    split_ifs
    · positivity
    · exact le_refl 0
  have hbound : ∀ d e f k : ℕ, estimate C d e f k ≤ C * r ^ (d + e + f + k) := by
    intro d e f k
    unfold estimate
    split_ifs with hc
    · obtain ⟨hd, he, hf, ha, hp⟩ := hc
      apply mul_le_mul_of_nonneg_left _ hC.le
      rw [hrpow]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have hal := alpha_le d e f hd he hf ha
      have hmax : max d (max e f) ≤ 4 * k := by
        have h16 : (10 : ℕ) ^ k ≤ 2 ^ (4 * k) := by
          rw [pow_mul]; exact Nat.pow_le_pow_left (by norm_num) k
        exact (Nat.pow_le_pow_iff_right (by norm_num)).1 (hp.trans h16)
      have hsum : d + e + f + k ≤ 13 * k := by
        have := le_max_left d (max e f)
        have := le_max_left e f
        have := le_max_right e f
        have := le_max_right d (max e f)
        omega
      have hsumR : ((d + e + f + k : ℕ) : ℝ) ≤ 13 * k := by exact_mod_cast hsum
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      nlinarith
    · positivity
  refine ⟨?_, ⟨r, hr0, hr1, hbound⟩, ?_⟩
  · intro hs
    have ht := hs.tendsto_atTop_zero
    have hge : ∀ n : ℕ, 10 * C ≤ 10 * C / (1 - (10 : ℝ) ^ alpha 4 4 (n + 3)) := by
      intro n
      have ha : alpha 4 4 (n + 3) < 0 := by
        unfold alpha
        have : (1 : ℝ) / ((n + 3 : ℕ) : ℝ) ≤ 1 / 3 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          push_cast; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
        push_cast at this ⊢
        linarith
      have h1 : (10 : ℝ) ^ alpha 4 4 (n + 3) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) ha
      have h2 : (0 : ℝ) < (10 : ℝ) ^ alpha 4 4 (n + 3) := by positivity
      rw [le_div_iff₀ (by linarith)]
      nlinarith
    have hev := ht.eventually (gt_mem_nhds (show (0 : ℝ) < 10 * C by linarith))
    obtain ⟨n, hn⟩ := hev.exists
    linarith [hge n]
  · have hg : Summable (fun n : ℕ => r ^ n) := summable_geometric_of_lt_one hr0.le hr1
    have hpos : ∀ n : ℕ, 0 ≤ r ^ n := fun n => by positivity
    have h2 := Summable.mul_of_nonneg hg hg (fun n => hpos n) (fun n => hpos n)
    have h3 := Summable.mul_of_nonneg hg h2 (fun n => hpos n)
      (fun x => mul_nonneg (hpos _) (hpos _))
    have h4 := Summable.mul_of_nonneg hg h3 (fun n => hpos n)
      (fun x => mul_nonneg (hpos _) (mul_nonneg (hpos _) (hpos _)))
    refine Summable.of_nonneg_of_le (fun p => hest0 _ _ _ _) (fun p => ?_) (h4.mul_left C)
    refine (hbound _ _ _ _).trans (le_of_eq ?_)
    simp only [pow_add]
    ring
