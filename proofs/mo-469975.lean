-- Upstream: statements/mo-469975.lean (declaration OMA.S_mo_469975.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_469975
import Mathlib

namespace OMA.S_mo_469975

open Finset

theorem sb_mem3 {A : Finset ℕ} {x y z : ℕ} :
    (x, y, z) ∈ threeAPSet A ↔ (x ∈ A ∧ y ∈ A ∧ z ∈ A) ∧ x + z = 2 * y := by
  simp only [threeAPSet, mem_filter, mem_product]

theorem sb_memE {A : Finset ℕ} {a b c d : ℕ} :
    (a, b, c, d) ∈ (A ×ˢ A ×ˢ A ×ˢ A).filter (fun t => t.1 + t.2.1 = t.2.2.1 + t.2.2.2) ↔
      (a ∈ A ∧ b ∈ A ∧ c ∈ A ∧ d ∈ A) ∧ a + b = c + d := by
  simp only [mem_filter, mem_product]

theorem sb_memP {a q X p : ℕ} :
    p ∈ primesInAP a q X ↔ (1 ≤ p ∧ p ≤ X) ∧ Nat.Prime p ∧ p % q = a % q := by
  simp only [primesInAP, mem_filter, mem_Icc]

theorem sb_nat {N u v : ℕ} (hu : u < N) (hv : v < N) : ((u : ZMod N) = (v : ZMod N) ↔ u = v) := by
  constructor
  · intro h
    have := congrArg ZMod.val h
    rwa [ZMod.val_cast_of_lt hu, ZMod.val_cast_of_lt hv] at this
  · rintro rfl; rfl

theorem sb_part1 (A : Finset ℕ) : A.card ≤ (threeAPSet A).card ∧ (threeAPSet A).card ≤ A.card ^ 2 ∧
    Even ((threeAPSet A).card - A.card) := by
  have hdiag : ((threeAPSet A).filter (fun t => t.1 = t.2.2)).card = A.card := by
    symm
    apply Finset.card_bij (fun y _ => (y, y, y))
    · intro y hy
      rw [mem_filter, sb_mem3]
      exact ⟨⟨⟨hy, hy, hy⟩, by omega⟩, rfl⟩
    · intro a _ b _ h
      simp only [Prod.mk.injEq] at h
      exact h.1
    · rintro ⟨x, y, z⟩ h
      rw [mem_filter, sb_mem3] at h
      obtain ⟨⟨⟨_, hy, _⟩, hs⟩, he⟩ := h
      have he' : x = z := he
      refine ⟨y, hy, ?_⟩
      have h3 : y = x := by omega
      have h4 : y = z := by omega
      rw [← h3, ← h4]
  have hswap : ((threeAPSet A).filter (fun t => t.1 < t.2.2)).card =
      ((threeAPSet A).filter (fun t => t.2.2 < t.1)).card := by
    apply Finset.card_bij (fun t _ => (t.2.2, t.2.1, t.1))
    · rintro ⟨x, y, z⟩ h
      rw [mem_filter, sb_mem3] at h ⊢
      obtain ⟨⟨⟨hx, hy, hz⟩, hs⟩, he⟩ := h
      simp only at he ⊢
      exact ⟨⟨⟨hz, hy, hx⟩, by omega⟩, he⟩
    · rintro ⟨x, y, z⟩ _ ⟨x', y', z'⟩ _ h
      simp only [Prod.mk.injEq] at h ⊢
      omega
    · rintro ⟨x, y, z⟩ h
      rw [mem_filter, sb_mem3] at h
      obtain ⟨⟨⟨hx, hy, hz⟩, hs⟩, he⟩ := h
      simp only at he
      refine ⟨(z, y, x), ?_, rfl⟩
      rw [mem_filter, sb_mem3]
      exact ⟨⟨⟨hz, hy, hx⟩, by omega⟩, he⟩
  have htot : (threeAPSet A).card = ((threeAPSet A).filter (fun t => t.1 < t.2.2)).card +
      ((threeAPSet A).filter (fun t => t.1 = t.2.2)).card +
      ((threeAPSet A).filter (fun t => t.2.2 < t.1)).card := by
    rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, Finset.card_eq_sum_ones]
    apply Finset.sum_congr rfl
    intro t _
    split_ifs <;> omega
  have hlow : A.card ≤ (threeAPSet A).card := by
    apply Finset.card_le_card_of_injOn (fun y => (y, y, y))
    · intro y hy
      simp only [Finset.mem_coe] at hy ⊢
      rw [sb_mem3]
      exact ⟨⟨hy, hy, hy⟩, by omega⟩
    · intro a _ b _ h
      simp only [Prod.mk.injEq] at h
      exact h.1
  have hup : (threeAPSet A).card ≤ A.card ^ 2 := by
    rw [sq, ← Finset.card_product]
    apply Finset.card_le_card_of_injOn (fun t => (t.1, t.2.1))
    · rintro ⟨x, y, z⟩ h
      simp only [Finset.mem_coe, sb_mem3] at h
      simp only [Finset.mem_coe, mem_product]
      exact ⟨h.1.1, h.1.2.1⟩
    · rintro ⟨x, y, z⟩ h ⟨x', y', z'⟩ h' e
      simp only [Finset.mem_coe, sb_mem3] at h h'
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      change x = x' at e1
      change y = y' at e2
      simp only [Prod.mk.injEq]
      omega
  exact ⟨hlow, hup, ⟨((threeAPSet A).filter (fun t => t.1 < t.2.2)).card, by omega⟩⟩

theorem sb_part1b (a q X x y z : ℕ) (h : (x, y, z) ∈ threeAPSet (primesInAP a q X)) (hxy : x ≤ y) :
    q ∣ (y - x) ∧ q ∣ (z - y) ∧ (2 < x → Nat.lcm 2 q ∣ (y - x)) := by
  rw [sb_mem3, sb_memP, sb_memP, sb_memP] at h
  obtain ⟨⟨⟨_, hpx, hx⟩, ⟨_, hpy, hy⟩, ⟨_, _, hz⟩⟩, hs⟩ := h
  have hyz : y ≤ z := by omega
  have d1 : q ∣ y - x := (Nat.modEq_iff_dvd' hxy).1 (show x % q = y % q by rw [hx, hy])
  refine ⟨d1, (Nat.modEq_iff_dvd' hyz).1 (show y % q = z % q by rw [hy, hz]), fun h2 => Nat.lcm_dvd ?_ d1⟩
  obtain ⟨k, hk⟩ := hpx.odd_of_ne_two (by omega)
  obtain ⟨l, hl⟩ := hpy.odd_of_ne_two (by omega)
  exact ⟨l - k, by omega⟩

theorem sb_image (B : Finset ℕ) (g : ℕ → ℕ) (hg : ∀ x z y w, g x + g z = g y + g w ↔ x + z = y + w) :
    (threeAPSet (B.image g)).card = (threeAPSet B).card ∧
      additiveEnergy (B.image g) = additiveEnergy B := by
  have ginj : ∀ x y, g x = g y → x = y := fun x y h => by
    have := (hg x 0 y 0).1 (by rw [h])
    omega
  constructor
  · symm
    apply Finset.card_bij (fun t _ => (g t.1, g t.2.1, g t.2.2))
    · rintro ⟨x, y, z⟩ h
      rw [sb_mem3] at h ⊢
      obtain ⟨⟨hx, hy, hz⟩, hs⟩ := h
      refine ⟨⟨mem_image_of_mem g hx, mem_image_of_mem g hy, mem_image_of_mem g hz⟩, ?_⟩
      rw [two_mul]
      exact (hg x z y y).2 (by omega)
    · rintro ⟨x, y, z⟩ _ ⟨x', y', z'⟩ _ h
      simp only [Prod.mk.injEq] at h ⊢
      exact ⟨ginj _ _ h.1, ginj _ _ h.2.1, ginj _ _ h.2.2⟩
    · rintro ⟨u, v, w⟩ h
      rw [sb_mem3] at h
      obtain ⟨⟨hu, hv, hw⟩, hs⟩ := h
      rw [mem_image] at hu hv hw
      obtain ⟨x, hx, rfl⟩ := hu
      obtain ⟨y, hy, rfl⟩ := hv
      obtain ⟨z, hz, rfl⟩ := hw
      refine ⟨(x, y, z), ?_, rfl⟩
      rw [sb_mem3]
      refine ⟨⟨hx, hy, hz⟩, ?_⟩
      have := (hg x z y y).1 (by rw [hs, two_mul])
      omega
  · unfold additiveEnergy
    symm
    apply Finset.card_bij (fun t _ => (g t.1, g t.2.1, g t.2.2.1, g t.2.2.2))
    · rintro ⟨a, b, c, d⟩ h
      rw [sb_memE] at h ⊢
      obtain ⟨⟨ha, hb, hc, hd⟩, hs⟩ := h
      exact ⟨⟨mem_image_of_mem g ha, mem_image_of_mem g hb, mem_image_of_mem g hc,
        mem_image_of_mem g hd⟩, (hg _ _ _ _).2 hs⟩
    · rintro ⟨a, b, c, d⟩ _ ⟨a', b', c', d'⟩ _ h
      simp only [Prod.mk.injEq] at h ⊢
      exact ⟨ginj _ _ h.1, ginj _ _ h.2.1, ginj _ _ h.2.2.1, ginj _ _ h.2.2.2⟩
    · rintro ⟨u, v, w, r⟩ h
      rw [sb_memE] at h
      obtain ⟨⟨hu, hv, hw, hr⟩, hs⟩ := h
      rw [mem_image] at hu hv hw hr
      obtain ⟨a, ha, rfl⟩ := hu
      obtain ⟨b, hb, rfl⟩ := hv
      obtain ⟨c, hc, rfl⟩ := hw
      obtain ⟨d, hd, rfl⟩ := hr
      refine ⟨(a, b, c, d), ?_, rfl⟩
      rw [sb_memE]
      exact ⟨⟨ha, hb, hc, hd⟩, (hg a b c d).1 hs⟩

theorem sb_part2 (a q X : ℕ) (hq : 0 < q) :
    (threeAPSet (primesInAP a q X)).card = (threeAPSet (compressedPrimes a q X)).card ∧
      additiveEnergy (primesInAP a q X) = additiveEnergy (compressedPrimes a q X) := by
  have hP : primesInAP a q X = (compressedPrimes a q X).image (fun m => q * m + a % q) := by
    ext p
    simp only [mem_image, compressedPrimes, mem_filter, mem_range]
    constructor
    · intro hp
      have hp' := sb_memP.1 hp
      have he : q * (p / q) + a % q = p := by rw [← hp'.2.2]; exact Nat.div_add_mod p q
      refine ⟨p / q, ⟨?_, ?_⟩, he⟩
      · have := Nat.div_le_self p q
        omega
      · rw [he]; exact hp
    · rintro ⟨m, ⟨_, hm⟩, rfl⟩
      exact hm
  have hg : ∀ x z y w, (q * x + a % q) + (q * z + a % q) = (q * y + a % q) + (q * w + a % q) ↔
      x + z = y + w := by
    intro x z y w
    constructor
    · intro h
      apply Nat.eq_of_mul_eq_mul_left hq
      rw [mul_add, mul_add]
      omega
    · intro h
      have := congrArg (q * ·) h
      simp only [mul_add] at this
      omega
  rw [hP]
  exact sb_image _ _ hg

theorem sb_part3 (N : ℕ) [NeZero N] (A : Finset ℕ) (hA : ∀ x ∈ A, 2 * x < N) :
    ((threeAPSet A).card : ℤ) = ∑ y ∈ A, sumConv N A (2 * (y : ZMod N)) ∧
      (additiveEnergy A : ℤ) = ∑ s : ZMod N, (sumConv N A s) ^ 2 := by
  constructor
  · rw [threeAPSet, Finset.natCast_card_filter]
    simp only [Finset.sum_product]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y hy
    rw [sumConv, Finset.natCast_card_filter]
    simp only [Finset.sum_product]
    apply Finset.sum_congr rfl
    intro x hx
    apply Finset.sum_congr rfl
    intro z hz
    have hxN := hA x hx
    have hzN := hA z hz
    have hyN := hA y hy
    have h2 : (2 : ZMod N) * (y : ZMod N) = ((2 * y : ℕ) : ZMod N) := by push_cast; rfl
    have h := sb_nat (N := N) (u := x + z) (v := 2 * y) (by omega) hyN
    rw [h2]
    by_cases hq : x + z = 2 * y
    · rw [if_pos hq, if_pos (h.2 hq)]
    · rw [if_neg hq, if_neg (fun h1 => hq (h.1 h1))]
  · have e1 : ∀ s : ZMod N, (sumConv N A s) ^ 2 = ∑ p ∈ A ×ˢ A, ∑ p' ∈ A ×ˢ A,
        (if ((p.1 + p.2 : ℕ) : ZMod N) = s then
          (if ((p'.1 + p'.2 : ℕ) : ZMod N) = s then (1 : ℤ) else 0) else 0) := by
      intro s
      rw [sumConv, Finset.natCast_card_filter, sq, Finset.sum_mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      apply Finset.sum_congr rfl
      intro p' _
      split_ifs <;> simp
    have e2 : ∑ s : ZMod N, (sumConv N A s) ^ 2 = ∑ p ∈ A ×ˢ A, ∑ p' ∈ A ×ˢ A,
        (if p.1 + p.2 = p'.1 + p'.2 then (1 : ℤ) else 0) := by
      simp_rw [e1]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro p hp
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro p' hp'
      rw [Finset.sum_ite_eq]
      simp only [Finset.mem_univ, if_true]
      rcases p with ⟨a, b⟩
      rcases p' with ⟨c, d⟩
      simp only [mem_product] at hp hp'
      have ha := hA a hp.1
      have hb := hA b hp.2
      have hc := hA c hp'.1
      have hd := hA d hp'.2
      have h := sb_nat (N := N) (u := c + d) (v := a + b) (by omega) (by omega)
      simp only
      by_cases hq : a + b = c + d
      · rw [if_pos hq, if_pos (h.2 (by omega))]
      · rw [if_neg hq, if_neg (fun h1 => hq (by have := h.1 h1; omega))]
    rw [e2, additiveEnergy, Finset.natCast_card_filter]
    simp only [Finset.sum_product]

theorem sb_part4 (N : ℕ) [NeZero N] (A : Finset ℕ) (hA : ∀ x ∈ A, 2 * x < N) :
    ((threeAPSet A).card : ℤ) ^ 2 ≤ (A.card : ℤ) * (additiveEnergy A : ℤ) := by
  obtain ⟨h1, h2⟩ := sb_part3 N A hA
  rw [h1, h2]
  refine sq_sum_le_card_mul_sum_sq.trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← Finset.sum_image (f := fun s => (sumConv N A s) ^ 2) (g := fun y : ℕ => 2 * (y : ZMod N))]
  · exact Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => sq_nonneg _)
  · intro x hx y hy h
    have hxN := hA x hx
    have hyN := hA y hy
    have h' : ((2 * x : ℕ) : ZMod N) = ((2 * y : ℕ) : ZMod N) := by push_cast; exact h
    have := (sb_nat hxN hyN).1 h'
    omega

theorem sb_main : type_of% @OMA.S_mo_469975.main := by
  refine ⟨⟨sb_part1, fun a q X x y z h hxy => sb_part1b a q X x y z h hxy⟩,
    fun a q X hq => sb_part2 a q X hq, ?_, ?_⟩
  · intro N _ A hA
    exact sb_part3 N A hA
  · intro N _ A hA
    exact sb_part4 N A hA

end OMA.S_mo_469975

theorem OMA.solution : type_of% @OMA.S_mo_469975.main := OMA.S_mo_469975.sb_main
