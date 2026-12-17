-- Upstream: statements/mo-500775.lean (declaration OMA.S_mo_500775.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_500775
import Mathlib

open OMA.S_mo_500775

namespace OMA.P_mo_500775

/-! Part 1 -/

instance instMulG (G : Grp) : Mul G.G := ⟨G.mul⟩
instance instOneG (G : Grp) : One G.G := ⟨G.one⟩
instance instInvG (G : Grp) : Inv G.G := ⟨G.inv⟩
instance instGroupG (G : Grp) : Group G.G :=
  Group.ofLeftAxioms G.mul_assoc G.one_mul G.mul_left_inv

theorem gm (G : Grp) (a b : G.G) : G.mul a b = a * b := rfl
theorem gi (G : Grp) (a : G.G) : G.inv a = a⁻¹ := rfl
theorem g1 (G : Grp) : G.one = 1 := rfl

theorem p1a (G : Grp) (L : LeviDecomp G) :
    (∀ r, L.Gphi.mem r → (L.Gphi0.mem r ↔ L.GX0.mem r)) ∧
    (∀ r₁ r₂, L.Gphi.mem r₁ → L.Gphi.mem r₂ →
      (SameCoset L.Gphi0 r₁ r₂ ↔ SameCoset L.GX0 r₁ r₂)) ∧
    (∀ g, ∃ r, L.Gphi.mem r ∧ SameCoset L.GX0 g r) := by
  have key : ∀ r, L.Gphi.mem r → (L.Gphi0.mem r ↔ L.GX0.mem r) := by
    intro r hr
    constructor
    · intro h
      rw [L.gx0_char]
      refine ⟨r, G.one, h, L.UX.one_mem, ?_⟩
      rw [gm, g1, mul_one]
    · intro h
      rw [L.gx0_char] at h
      obtain ⟨r', u, hr', hu, rfl⟩ := h
      have hr'G : L.Gphi.mem r' := L.gphi0_normal.1 hr'
      have huG : L.Gphi.mem u := by
        have := L.Gphi.mul_mem (L.Gphi.inv_mem hr'G) hr
        rw [gm, gi, gm, ← mul_assoc, inv_mul_cancel, one_mul] at this
        exact this
      have := L.disjoint u huG hu
      rw [this, gm, g1, mul_one]
      exact hr'
  refine ⟨key, ?_, ?_⟩
  · intro r₁ r₂ h1 h2
    exact key _ (L.Gphi.mul_mem (L.Gphi.inv_mem h1) h2)
  · intro g
    obtain ⟨r, u, hr, hu, rfl⟩ := L.factor g
    refine ⟨r, hr, ?_⟩
    unfold SameCoset
    rw [L.gx0_char]
    refine ⟨G.one, G.inv u, L.Gphi0.one_mem, L.UX.inv_mem hu, ?_⟩
    simp only [gm, gi, g1]
    group

theorem p1b (G Gad : Grp) (I : CentralIsogeny G Gad)
    (Gphi Gphi0 : Subgrp G) (GadPhi0 : Subgrp Gad) :
    IsNormalIn Gphi Gphi0 →
    (∀ z, I.Z.mem z → Gphi.mem z) →
    (∀ y, GadPhi0.mem y ↔ ∃ r, Gphi0.mem r ∧ I.pi.toFun r = y) →
    (∀ r, Gphi.mem r →
      (GadPhi0.mem (I.pi.toFun r) ↔ ∃ z, I.Z.mem z ∧ SameCoset Gphi0 r z)) ∧
    (∀ z, I.Z.mem z → (SameCoset Gphi0 z G.one ↔ Gphi0.mem z)) := by
  intro hN _ hGad
  let f : G.G →* Gad.G := MonoidHom.mk' I.pi.toFun I.pi.map_mul
  have hf : ∀ x, f x = I.pi.toFun x := fun _ => rfl
  refine ⟨fun r hr => ⟨?_, ?_⟩, fun z _ => ?_⟩
  · intro h
    obtain ⟨r', hr', he⟩ := (hGad _).1 h
    refine ⟨G.mul (G.inv r') r, ?_, ?_⟩
    · rw [← I.ker_eq, ← hf, gm, gi, map_mul, map_inv, hf, hf, he, g1, inv_mul_cancel]
    · unfold SameCoset
      have := hN.2 (Gphi.inv_mem hr) (Gphi0.inv_mem hr')
      simp only [gm, gi] at this ⊢
      convert this using 1
      group
  · rintro ⟨z, hz, hs⟩
    refine (hGad _).2 ⟨G.mul (G.inv z) r, ?_, ?_⟩
    · have := Gphi0.inv_mem hs
      simp only [gm, gi] at this ⊢
      convert this using 1
      group
    · have hz1 : f z = 1 := (I.ker_eq z).2 hz
      rw [← hf, gm, gi, map_mul, map_inv, hz1, inv_one, one_mul]
      exact hf r
  · unfold SameCoset
    constructor
    · intro h
      have := Gphi0.inv_mem h
      simp only [gm, gi, g1] at this ⊢
      simpa using this
    · intro h
      have := Gphi0.inv_mem h
      simp only [gm, gi, g1] at this ⊢
      simpa using this

/-! Part 2 -/

theorem bez : ∀ l : List (Nat × Nat), ∃ u : Fin l.length → ℤ,
    ∑ j, u j * ((l.get j).1 : ℤ) = (listGcd (partSizes l) : ℤ)
  | [] => ⟨Fin.elim0, by simp [listGcd, partSizes]⟩
  | p :: ps => by
    obtain ⟨u, hu⟩ := bez ps
    refine ⟨Fin.cons (Nat.gcdA p.1 (listGcd (partSizes ps)))
      (fun j => Nat.gcdB p.1 (listGcd (partSizes ps)) * u j), ?_⟩
    show ∑ j : Fin (ps.length + 1), _ = _
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, List.get_eq_getElem, List.length_cons,
      Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]
    simp only [List.get_eq_getElem] at hu
    have : ∑ x : Fin ps.length, Nat.gcdB p.1 (listGcd (partSizes ps)) * u x * (ps[x.val].1 : ℤ)
        = Nat.gcdB p.1 (listGcd (partSizes ps)) * (listGcd (partSizes ps) : ℤ) := by
      rw [← hu, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [this]
    simp only [listGcd, partSizes, List.map_cons]
    rw [Nat.gcd_eq_gcd_ab]
    ring

theorem gcd_dvd : ∀ (l : List (Nat × Nat)) (j : Fin l.length),
    listGcd (partSizes l) ∣ (l.get j).1
  | [], j => j.elim0
  | p :: ps, j => by
    refine Fin.cases ?_ (fun j => ?_) j
    · simp only [listGcd, partSizes, List.map_cons, List.get_eq_getElem, Fin.val_zero,
        List.getElem_cons_zero]
      exact Nat.gcd_dvd_left _ _
    · have := gcd_dvd ps j
      simp only [listGcd, partSizes, List.map_cons, List.get_eq_getElem, Fin.val_succ,
        List.getElem_cons_succ] at this ⊢
      exact (Nat.gcd_dvd_right _ _).trans this

theorem gcd_dvd_sum : ∀ (l : List (Nat × Nat)), listGcd (partSizes l) ∣ partSum l
  | [] => by simp [listGcd, partSizes, partSum]
  | p :: ps => by
    have := gcd_dvd_sum ps
    simp only [listGcd, partSizes, partSum, List.map_cons, List.foldr_cons] at this ⊢
    exact dvd_add ((Nat.gcd_dvd_left _ _).mul_right _) ((Nat.gcd_dvd_right _ _).trans this)

theorem gcd_pos (l : List (Nat × Nat)) (h : IsTypeAPart l) : 1 ≤ listGcd (partSizes l) := by
  obtain ⟨hne, hall⟩ := h
  cases l with
  | nil => exact absurd rfl hne
  | cons p ps =>
    simp only [listGcd, partSizes, List.map_cons]
    exact Nat.pos_of_ne_zero (fun h0 => by
      have := (Nat.gcd_eq_zero_iff.1 h0).1
      have := (hall p (List.mem_cons_self ..)).1
      omega)

theorem p2 (parts : List (Nat × Nat)) (hp : IsTypeAPart parts) :
    let k := parts.length
    let vec : Fin k → Nat := fun j => (parts.get j).1
    let d := listGcd (partSizes parts)
    1 ≤ d ∧
    (∃ (toFin : (Fin k → Int) → Fin d) (fromFin : Fin d → (Fin k → Int)),
      (∀ c, IsTorsMod vec (fromFin c)) ∧
      (∀ c, toFin (fromFin c) = c) ∧
      (∀ a b, ModVec vec a b → toFin a = toFin b) ∧
      (∀ a, IsTorsMod vec a → ModVec vec a (fromFin (toFin a))) ∧
      (∀ a b, (toFin (fun j => a j + b j)).val = ((toFin a).val + (toFin b).val) % d)) ∧
    (d ∣ partSum parts) := by
  intro k vec d
  have hd : 1 ≤ d := gcd_pos parts hp
  have hdz : (0 : ℤ) < d := by exact_mod_cast hd
  obtain ⟨u, hu⟩ := bez parts
  have hdv : ∀ j, d ∣ vec j := gcd_dvd parts
  let w : Fin k → ℤ := fun j => ((vec j / d : ℕ) : ℤ)
  have hvw : ∀ j, (vec j : ℤ) = d * w j := fun j => by
    simp only [w]
    exact_mod_cast (Nat.mul_div_cancel' (hdv j)).symm
  have huw : ∑ j, u j * w j = 1 := by
    have h1 : (d : ℤ) * ∑ j, u j * w j = d := by
      rw [Finset.mul_sum]
      conv_rhs => rw [← hu]
      refine Finset.sum_congr rfl fun j _ => ?_
      show (d : ℤ) * (u j * w j) = u j * (vec j : ℤ)
      rw [hvw]; ring
    have := hdz.ne'
    calc ∑ j, u j * w j = (d : ℤ) * (∑ j, u j * w j) / d := by
          rw [Int.mul_ediv_cancel_left _ this]
      _ = 1 := by rw [h1, Int.ediv_self this]
  let t : (Fin k → ℤ) → ℤ := fun a => ∑ j, u j * a j
  have tmod_lt : ∀ a, (t a % d).toNat < d := fun a => by
    have h1 := Int.emod_nonneg (t a) hdz.ne'
    have h2 := Int.emod_lt_of_pos (t a) hdz
    omega
  let toFin : (Fin k → ℤ) → Fin d := fun a => ⟨(t a % d).toNat, tmod_lt a⟩
  let fromFin : Fin d → (Fin k → ℤ) := fun c j => (c.val : ℤ) * w j
  have tval : ∀ a, ((toFin a).val : ℤ) = t a % d := fun a => by
    show (((t a % d).toNat : ℕ) : ℤ) = t a % d
    exact Int.toNat_of_nonneg (Int.emod_nonneg _ hdz.ne')
  refine ⟨hd, ⟨toFin, fromFin, ?_, ?_, ?_, ?_, ?_⟩, gcd_dvd_sum parts⟩
  · intro c
    refine ⟨d, hd, c.val, fun j => ?_⟩
    show (d : ℤ) * ((c.val : ℤ) * w j) - 0 = (c.val : ℤ) * (vec j : ℤ)
    rw [hvw]; ring
  · intro c
    apply Fin.ext
    have : t (fromFin c) = c.val := by
      show ∑ j, u j * ((c.val : ℤ) * w j) = c.val
      calc ∑ j, u j * ((c.val : ℤ) * w j) = (c.val : ℤ) * ∑ j, u j * w j := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
        _ = c.val := by rw [huw, mul_one]
    have h2 := tval (fromFin c)
    rw [this, Int.emod_eq_of_lt (by positivity) (by exact_mod_cast c.isLt)] at h2
    exact_mod_cast h2
  · rintro a b ⟨q, hq⟩
    apply Fin.ext
    have : t a = t b + q * d := by
      show ∑ j, u j * a j = ∑ j, u j * b j + q * d
      have : ∀ j, a j = b j + q * (vec j : ℤ) := fun j => by linarith [hq j]
      simp only [this, mul_add, Finset.sum_add_distrib]
      congr 1
      rw [← hu, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    have h1 := tval a
    have h2 := tval b
    rw [this, Int.add_mul_emod_self_right] at h1
    exact_mod_cast h1.trans h2.symm
  · rintro a ⟨m, hm, q, hq⟩
    have hq' : ∀ j, (m : ℤ) * a j = q * vec j := fun j => by linarith [hq j]
    have hmt : (m : ℤ) * t a = q * d := by
      show (m : ℤ) * ∑ j, u j * a j = q * d
      rw [← hu, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have := hq' j
      linear_combination u j * this
    have haj : ∀ j, a j = t a * w j := fun j => by
      have hm0 : (m : ℤ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
      apply mul_left_cancel₀ hm0
      rw [hq' j, hvw]; linear_combination (-(w j)) * hmt
    refine ⟨t a / d, fun j => ?_⟩
    show a j - ((toFin a).val : ℤ) * w j = t a / d * (vec j : ℤ)
    rw [tval, haj j, hvw]
    have := Int.mul_ediv_add_emod (t a) (d : ℤ)
    linear_combination (w j) * this.symm
  · intro a b
    have h1 := tval (fun j => a j + b j)
    have hab : t (fun j => a j + b j) = t a + t b := by
      show ∑ j, u j * (a j + b j) = ∑ j, u j * a j + ∑ j, u j * b j
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hab, Int.add_emod, ← tval, ← tval] at h1
    have : (((toFin a).val + (toFin b).val) % d : ℕ) = ((((toFin a).val : ℤ) +
        ((toFin b).val : ℤ)) % (d : ℤ)) := by push_cast; rfl
    exact_mod_cast h1.trans this.symm


/-! Part 3 -/

theorem p3a (parts : List (Nat × Nat)) :
    centerImgC parts = (fun _ => false) ↔ ∀ p ∈ evenParts parts, p.2 % 2 = 0 := by
  constructor
  · intro h p hp
    obtain ⟨j, rfl⟩ := List.get_of_mem hp
    have := congrFun h j
    simp only [centerImgC] at this
    have h2 : ¬ ((evenParts parts).get j).2 % 2 = 1 := by
      intro h3; rw [h3] at this; exact absurd this (by decide)
    omega
  · intro h
    funext j
    have := h _ (List.get_mem _ j)
    simp only [centerImgC, this]
    rfl

theorem p3b (parts : List (Nat × Nat)) (hex : ∃ p ∈ evenParts parts, p.2 % 2 = 1) :
    let a := (evenParts parts).length
    ∃ (q : (Fin a → Bool) → (Fin (a - 1) → Bool))
      (s : (Fin (a - 1) → Bool) → (Fin a → Bool)),
      (∀ u v, q (vecXor u v) = vecXor (q u) (q v)) ∧
      (∀ w, q (s w) = w) ∧
      (∀ v, q v = (fun _ => false) ↔ v = (fun _ => false) ∨ v = centerImgC parts) := by
  intro a
  set c := centerImgC parts with hc
  obtain ⟨p, hp, hp1⟩ := hex
  obtain ⟨j0, hj0⟩ := List.get_of_mem hp
  have hcj0 : c j0 = true := by
    simp only [hc, centerImgC, hj0, hp1]; rfl
  let e : Fin (a - 1) → Fin a := fun i =>
    if h : i.val < j0.val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩
  have he_ne : ∀ i, e i ≠ j0 := by
    intro i h
    simp only [e] at h
    split_ifs at h with h1
    · have := congrArg Fin.val h; simp at this; omega
    · have := congrArg Fin.val h; simp at this; omega
  have he_surj : ∀ j, j ≠ j0 → ∃ i, e i = j := by
    intro j hj
    have hj' : j.val ≠ j0.val := fun h => hj (Fin.ext h)
    by_cases h : j.val < j0.val
    · refine ⟨⟨j.val, by omega⟩, ?_⟩
      apply Fin.ext
      simp [e, h]
    · refine ⟨⟨j.val - 1, by omega⟩, ?_⟩
      simp only [e]
      rw [dif_neg (by simp; omega)]
      ext; simp; omega
  let q : (Fin a → Bool) → (Fin (a - 1) → Bool) := fun v i => xor (v (e i)) (v j0 && c (e i))
  let s : (Fin (a - 1) → Bool) → (Fin a → Bool) := fun w j =>
    if h : j.val < j0.val then w ⟨j.val, by omega⟩
    else if h2 : j.val = j0.val then false else w ⟨j.val - 1, by omega⟩
  refine ⟨q, s, ?_, ?_, ?_⟩
  · intro u v
    funext i
    simp only [q, vecXor]
    cases u (e i) <;> cases v (e i) <;> cases u j0 <;> cases v j0 <;> cases c (e i) <;> rfl
  · intro w
    funext i
    have hs0 : s w j0 = false := by simp [s]
    simp only [q, hs0, Bool.false_and, Bool.xor_false]
    simp only [s, e]
    by_cases h : i.val < j0.val
    · simp [h]
    · simp only [dif_neg h]
      rw [dif_neg (by first | omega | (simp; omega)), dif_neg (by first | omega | (simp; omega))]
      congr 1
      all_goals (try (ext; simp; try omega))
  · intro v
    constructor
    · intro hq
      have key : ∀ j, v j = (v j0 && c j) := by
        intro j
        by_cases hj : j = j0
        · subst hj; rw [hcj0, Bool.and_true]
        · obtain ⟨i, rfl⟩ := he_surj j hj
          have := congrFun hq i
          simp only [q] at this
          revert this
          cases v (e i) <;> cases v j0 <;> cases c (e i) <;> simp
      cases hv : v j0
      · left; funext j; rw [key j, hv]; rfl
      · right; funext j; rw [key j, hv]; rfl
    · rintro (rfl | rfl)
      · funext i; rfl
      · funext i
        simp only [q, hcj0, Bool.true_and, Bool.xor_self]

/-! Part 5 -/

theorem foldr_eq_sum (l : List Nat) : l.foldr (· + ·) 0 = l.sum := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem tri1 (r : Nat) (h : 1 ≤ r) : r * (r + 1) / 2 ≠ 0 := by
  intro h0
  rw [Nat.div_eq_zero_iff] at h0
  rcases h0 with h0 | h0
  · omega
  · nlinarith

theorem tri2 (r : Nat) (h : 1 ≤ r) : r * (r - 1) / 2 = 0 ↔ r = 1 := by
  constructor
  · intro h0
    rw [Nat.div_eq_zero_iff] at h0
    rcases h0 with h0 | h0
    · omega
    · by_contra hne
      have h2 : 2 ≤ r := by omega
      have : 2 ≤ r * (r - 1) := by
        have : 1 ≤ r - 1 := by omega
        nlinarith
      omega
  · rintro rfl; rfl

theorem sumsq_pos (l : List (Nat × Nat)) (h : ∀ p ∈ l, 1 ≤ p.2) (hne : l ≠ []) :
    1 ≤ (l.map (fun p => p.2 * p.2)).foldr (· + ·) 0 := by
  cases l with
  | nil => exact absurd rfl hne
  | cons p ps =>
    simp only [List.map_cons, List.foldr_cons]
    have := h p (List.mem_cons_self ..)
    nlinarith

theorem p5a (parts : List (Nat × Nat)) (hp : IsTypeAPart parts) :
    dimA parts = 0 ↔ ∃ n, parts = [(n, 1)] ∧ 1 ≤ n := by
  obtain ⟨hne, hall⟩ := hp
  cases parts with
  | nil => exact absurd rfl hne
  | cons p ps =>
    simp only [dimA, List.map_cons, List.foldr_cons]
    have hp1 := hall p (List.mem_cons_self ..)
    constructor
    · intro h
      by_cases hps : ps = []
      · subst hps
        simp only [List.map_nil, List.foldr_nil] at h
        have hle : p.2 * p.2 ≤ 1 := by omega
        have : p.2 = 1 := by nlinarith [hp1.2]
        exact ⟨p.1, by rw [← this], hp1.1⟩
      · have := sumsq_pos ps (fun q hq => (hall q (List.mem_cons_of_mem _ hq)).2) hps
        have h11 := Nat.mul_le_mul hp1.2 hp1.2
        omega
    · rintro ⟨n, hpn, _⟩
      simp only [List.cons.injEq] at hpn
      obtain ⟨rfl, rfl⟩ := hpn
      rfl

theorem p5c (parts : List (Nat × Nat)) (hp : IsSympPart parts) :
    dimC parts = 0 ↔ ∀ p ∈ parts, p.1 % 2 = 0 ∧ p.2 = 1 := by
  simp only [dimC, foldr_eq_sum, List.sum_eq_zero_iff, List.mem_map]
  constructor
  · intro h p hpm
    have h0 := h _ ⟨p, hpm, rfl⟩
    obtain ⟨h1, h2, _⟩ := hp p hpm
    by_cases hodd : p.1 % 2 = 1
    · simp only [hodd] at h0
      exact absurd h0 (tri1 _ h2)
    · simp only [show (p.1 % 2 == 1) = false by simp [hodd]] at h0
      exact ⟨by omega, (tri2 _ h2).1 h0⟩
  · rintro h x ⟨p, hpm, rfl⟩
    obtain ⟨h1, h2⟩ := h p hpm
    simp only [h1]
    rw [h2]
    rfl

theorem p5bd (parts : List (Nat × Nat)) (hp : IsOrthPart parts) :
    dimBD parts = 0 ↔ ∀ p ∈ parts, p.1 % 2 = 1 ∧ p.2 = 1 := by
  simp only [dimBD, foldr_eq_sum, List.sum_eq_zero_iff, List.mem_map]
  constructor
  · intro h p hpm
    have h0 := h _ ⟨p, hpm, rfl⟩
    obtain ⟨h1, h2, _⟩ := hp p hpm
    by_cases hodd : p.1 % 2 = 1
    · simp only [hodd] at h0
      exact ⟨hodd, (tri2 _ h2).1 h0⟩
    · simp only [show (p.1 % 2 == 1) = false by simp [hodd]] at h0
      exact absurd h0 (tri1 _ h2)
  · rintro h x ⟨p, hpm, rfl⟩
    obtain ⟨h1, h2⟩ := h p hpm
    simp only [h1]
    rw [h2]
    rfl

theorem spin_iff (parts : List (Nat × Nat)) :
    spinPi1Nontrivial parts = true ↔ ∃ p ∈ oddParts parts, 2 ≤ p.2 := by
  simp [spinPi1Nontrivial]

theorem spin_false (parts : List (Nat × Nat)) (hp : IsOrthPart parts) (h : dimBD parts = 0) :
    spinPi1Nontrivial parts = false := by
  have h' := (p5bd parts hp).1 h
  cases hs : spinPi1Nontrivial parts
  · rfl
  · obtain ⟨p, hpm, hp2⟩ := (spin_iff parts).1 hs
    simp only [oddParts, List.mem_filter] at hpm
    have := (h' p hpm.1).2
    omega

/-! Part 4 -/

theorem xf_false : ∀ n, xorFinAux n (fun _ => false) = false
  | 0 => rfl
  | n + 1 => by simp only [xorFinAux, xf_false n]; rfl

theorem bx4 (a b c d : Bool) : xor (xor a b) (xor c d) = xor (xor a c) (xor b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem xf_xor : ∀ (n : Nat) (f g : Fin n → Bool),
    xorFinAux n (fun j => xor (f j) (g j)) = xor (xorFinAux n f) (xorFinAux n g)
  | 0, _, _ => rfl
  | n + 1, f, g => by
    simp only [xorFinAux]
    rw [xf_xor n]
    exact bx4 _ _ _ _

theorem xf_and : ∀ (n : Nat) (c : Bool) (f : Fin n → Bool),
    xorFinAux n (fun j => c && f j) = (c && xorFinAux n f)
  | 0, c, _ => by cases c <;> rfl
  | n + 1, c, f => by
    simp only [xorFinAux]
    rw [xf_and n]
    cases c <;> simp

theorem xf_tail (g : Nat → Bool) (m : Nat) (hg : ∀ k, m ≤ k → g k = false) :
    ∀ n, m ≤ n → xorFinAux n (fun j => g j.val) = xorFinAux m (fun j => g j.val) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hmn ih =>
    simp only [xorFinAux]
    rw [ih, hg n hmn]
    simp

theorem beta_tail (gv gw : Nat → Bool) (m : Nat) (hv : ∀ k, m ≤ k → gv k = false)
    (hw : ∀ k, m ≤ k → gw k = false) (n : Nat) (hn : m ≤ n) :
    cliffBeta (b := n) (fun j => gv j.val) (fun j => gw j.val) =
      cliffBeta (b := m) (fun j => gv j.val) (fun j => gw j.val) := by
  unfold cliffBeta
  have inner : ∀ (N : Nat), m ≤ N → ∀ j : Nat,
      xorFinAux N (fun k => decide (k.val ≤ j) && gv j && gw k.val) =
        xorFinAux m (fun k => decide (k.val ≤ j) && gv j && gw k.val) := by
    intro N hN j
    exact xf_tail (fun k => decide (k ≤ j) && gv j && gw k) m
      (fun k hk => by simp [hw k hk]) N hN
  have h1 : xorFinAux n (fun j => xorFinAux n (fun k => decide (k.val ≤ j.val) && gv j.val &&
      gw k.val)) = xorFinAux n (fun j => xorFinAux m (fun k => decide (k.val ≤ j.val) &&
      gv j.val && gw k.val)) := by
    congr 1; funext j; exact inner n hn j.val
  have h2 : xorFinAux m (fun j => xorFinAux m (fun k => decide (k.val ≤ j.val) && gv j.val &&
      gw k.val)) = xorFinAux m (fun j => xorFinAux m (fun k => decide (k.val ≤ j.val) &&
      gv j.val && gw k.val)) := rfl
  rw [h1]
  exact xf_tail (fun j => xorFinAux m (fun k => decide (k.val ≤ j) && gv j && gw k.val)) m
    (fun k hk => by simp [hv k hk, xf_false]) n hn

theorem beta_zero_left {b : Nat} (w : Fin b → Bool) : cliffBeta (fun _ => false) w = false := by
  simp [cliffBeta, xf_false]

theorem beta_zero_right {b : Nat} (v : Fin b → Bool) : cliffBeta v (fun _ => false) = false := by
  simp [cliffBeta, xf_false]

theorem beta_add_left {b : Nat} (v v' w : Fin b → Bool) :
    cliffBeta (vecXor v v') w = xor (cliffBeta v w) (cliffBeta v' w) := by
  unfold cliffBeta vecXor
  rw [← xf_xor]
  congr 1; funext j
  rw [← xf_xor]
  congr 1; funext k
  cases decide (k.val ≤ j.val) <;> cases v j <;> cases v' j <;> cases w k <;> rfl

theorem beta_add_right {b : Nat} (v w w' : Fin b → Bool) :
    cliffBeta v (vecXor w w') = xor (cliffBeta v w) (cliffBeta v w') := by
  unfold cliffBeta vecXor
  rw [← xf_xor]
  congr 1; funext j
  rw [← xf_xor]
  congr 1; funext k
  cases decide (k.val ≤ j.val) <;> cases v j <;> cases w k <;> cases w' k <;> rfl

theorem beta_succ (n : Nat) (v w : Fin (n + 1) → Bool) :
    cliffBeta v w = xor (cliffBeta (fun j : Fin n => v ⟨j.val, by omega⟩)
      (fun j : Fin n => w ⟨j.val, by omega⟩)) (v ⟨n, by omega⟩ && parityOf w) := by
  unfold cliffBeta parityOf
  conv_lhs => rw [xorFinAux]
  congr 1
  · congr 1; funext j
    rw [xorFinAux]
    have : decide (n ≤ j.val) = false := by simp
    simp only [this, Bool.false_and, Bool.xor_false]
  · have : ∀ k : Fin (n + 1), decide (k.val ≤ n) = true := fun k => by simp; omega
    simp only [this, Bool.true_and]
    exact xf_and _ _ _

theorem comm_id : ∀ (n : Nat) (v w : Fin n → Bool),
    xor (cliffBeta v w) (cliffBeta w v) = xor (parityOf v && parityOf w) (interParity v w)
  | 0, _, _ => rfl
  | n + 1, v, w => by
    have ih := comm_id n (fun j : Fin n => v ⟨j.val, by omega⟩)
      (fun j : Fin n => w ⟨j.val, by omega⟩)
    rw [beta_succ, beta_succ]
    have pv : parityOf v = xor (parityOf (fun j : Fin n => v ⟨j.val, by omega⟩))
      (v ⟨n, by omega⟩) := rfl
    have pw : parityOf w = xor (parityOf (fun j : Fin n => w ⟨j.val, by omega⟩))
      (w ⟨n, by omega⟩) := rfl
    have iv : interParity v w = xor (interParity (fun j : Fin n => v ⟨j.val, by omega⟩)
      (fun j : Fin n => w ⟨j.val, by omega⟩)) (v ⟨n, by omega⟩ && w ⟨n, by omega⟩) := rfl
    rw [pv, pw, iv]
    revert ih
    generalize cliffBeta (fun j : Fin n => v ⟨j.val, by omega⟩)
      (fun j : Fin n => w ⟨j.val, by omega⟩) = B1
    generalize cliffBeta (fun j : Fin n => w ⟨j.val, by omega⟩)
      (fun j : Fin n => v ⟨j.val, by omega⟩) = B2
    generalize parityOf (fun j : Fin n => v ⟨j.val, by omega⟩) = P1
    generalize parityOf (fun j : Fin n => w ⟨j.val, by omega⟩) = P2
    generalize interParity (fun j : Fin n => v ⟨j.val, by omega⟩)
      (fun j : Fin n => w ⟨j.val, by omega⟩) = I
    generalize v ⟨n, by omega⟩ = a
    generalize w ⟨n, by omega⟩ = c
    revert B1 B2 P1 P2 I a c
    decide

theorem vx_self {b : Nat} (v : Fin b → Bool) : vecXor v v = fun _ => false := by
  funext j; simp [vecXor]

theorem vx_comm {b : Nat} (v w : Fin b → Bool) : vecXor v w = vecXor w v := by
  funext j; simp [vecXor, Bool.xor_comm]

theorem vx_assoc {b : Nat} (u v w : Fin b → Bool) :
    vecXor (vecXor u v) w = vecXor u (vecXor v w) := by
  funext j; simp [vecXor, Bool.xor_assoc]

theorem vx_zero {b : Nat} (v : Fin b → Bool) : vecXor (fun _ => false) v = v := by
  funext j; simp [vecXor]

theorem vx_zero' {b : Nat} (v : Fin b → Bool) : vecXor v (fun _ => false) = v := by
  funext j; simp [vecXor]

theorem par_xor {b : Nat} (v w : Fin b → Bool) :
    parityOf (vecXor v w) = xor (parityOf v) (parityOf w) := xf_xor b v w

theorem par_zero (b : Nat) : parityOf (fun _ : Fin b => false) = false := xf_false b

def toH (b : Nat) (v : Fin b → Bool) : Fin (b - 1) → Bool := fun i => v ⟨i.val, by omega⟩
def fromH (b : Nat) (w : Fin (b - 1) → Bool) : Fin b → Bool := fun j =>
  if h : j.val < b - 1 then w ⟨j.val, h⟩ else parityOf w

theorem p4h (b : Nat) :
    ∃ (toH : (Fin b → Bool) → (Fin (b - 1) → Bool))
       (fromH : (Fin (b - 1) → Bool) → (Fin b → Bool)),
      (∀ u v, toH (vecXor u v) = vecXor (toH u) (toH v)) ∧
      (∀ w, IsEvenVec (fromH w)) ∧
      (∀ v, IsEvenVec v → fromH (toH v) = v) ∧
      (∀ w, toH (fromH w) = w) := by
  refine ⟨toH b, fromH b, fun u v => rfl, ?_, ?_, ?_⟩
  · intro w
    cases b with
    | zero => rfl
    | succ n =>
      show xorFinAux (n + 1) (fromH (n + 1) w) = false
      rw [xorFinAux]
      have h1 : (fun j : Fin n => fromH (n + 1) w ⟨j.val, by omega⟩) = w := by
        funext j; simp [fromH]
      have h2 : fromH (n + 1) w ⟨n, by omega⟩ = parityOf w := by simp [fromH]
      rw [h1, h2]
      simp [parityOf]
  · intro v hv
    funext j
    by_cases h : j.val < b - 1
    · simp [fromH, toH, h]
    · simp only [fromH, dif_neg h]
      cases b with
      | zero => exact j.elim0
      | succ n =>
        have hj : j = ⟨n, by omega⟩ := by ext; simp; omega
        rw [hj]
        have : xor (xorFinAux n (fun i : Fin n => v ⟨i.val, by omega⟩)) (v ⟨n, by omega⟩) = false
          := hv
        show xorFinAux n (fun i : Fin n => v ⟨i.val, by omega⟩) = v ⟨n, by omega⟩
        revert this
        cases xorFinAux n (fun i : Fin n => v ⟨i.val, by omega⟩) <;>
          cases v ⟨n, by omega⟩ <;> simp
  · intro w
    funext i
    simp [toH, fromH, i.isLt]

theorem pe {b : Nat} {a a' : Bool} {v v' : Fin b → Bool} (h1 : a = a') (h2 : v = v') :
    ((a, v) : CliffElem b) = (a', v') := by
  subst h1; subst h2; rfl

theorem cliff_assoc {b : Nat} (x y z : CliffElem b) :
    cliffMul (cliffMul x y) z = cliffMul x (cliffMul y z) := by
  obtain ⟨x1, v⟩ := x
  obtain ⟨y1, w⟩ := y
  obtain ⟨z1, u⟩ := z
  simp only [cliffMul, beta_add_left, beta_add_right, vx_assoc]
  congr 1
  generalize cliffBeta v w = A
  generalize cliffBeta v u = B
  generalize cliffBeta w u = C
  revert A B C x1 y1 z1
  decide

theorem par01 (b : Nat) (hb : 2 ≤ b) : parityOf (fun j : Fin b => decide (j.val < 2)) = false :=
  (xf_tail (fun k => decide (k < 2)) 2 (fun k hk => by simp; omega) b hb).trans rfl

theorem comm_iff (b : Nat) : (∀ x y : CliffElem b, IsCliffEven x → IsCliffEven y →
    cliffMul x y = cliffMul y x) ↔ b ≤ 2 := by
  constructor
  · intro h
    by_contra hb
    push_neg at hb
    let v : Fin b → Bool := fun j => decide (j.val < 2)
    let w : Fin b → Bool := fun j => (decide (j.val = 1) || decide (j.val = 2))
    have hv : parityOf v = false := par01 b (by omega)
    have hw : parityOf w = false :=
      (xf_tail (fun k => (decide (k = 1) || decide (k = 2))) 3
        (fun k hk => by simp; omega) b (by omega)).trans rfl
    have hI : interParity v w = true :=
      (xf_tail (fun k => decide (k < 2) && (decide (k = 1) || decide (k = 2))) 2
        (fun k hk => by simp; omega) b (by omega)).trans rfl
    have := h (false, v) (false, w) hv hw
    have h1 := congrArg Prod.fst this
    simp only [cliffMul, Bool.xor_false] at h1
    have hc := comm_id b v w
    simp only [Bool.false_xor] at h1
    rw [hv, hw, hI, h1] at hc
    simp at hc
  · intro hb x y hx hy
    obtain ⟨x1, v⟩ := x
    obtain ⟨y1, w⟩ := y
    have hx' : parityOf v = false := hx
    have hy' : parityOf w = false := hy
    have hI : interParity v w = false := by
      clear hx hy
      revert hx' hy'
      revert v w
      interval_cases b <;> decide
    have hc := comm_id b v w
    rw [hx', hy', hI] at hc
    simp only [cliffMul]
    refine pe ?_ (vx_comm v w)
    revert hc
    clear hx hy
    generalize cliffBeta v w = A
    generalize cliffBeta w v = B
    revert A B x1 y1
    decide

theorem comm_formula {b : Nat} (x y : CliffElem b) (hx : IsCliffEven x) (hy : IsCliffEven y) :
    cliffMul x y = if interParity x.2 y.2 then cliffMul (cliffZ0 b) (cliffMul y x)
      else cliffMul y x := by
  obtain ⟨x1, v⟩ := x
  obtain ⟨y1, w⟩ := y
  have hx' : parityOf v = false := hx
  have hy' : parityOf w = false := hy
  have hc := comm_id b v w
  rw [hx', hy'] at hc
  simp only at hc ⊢
  split_ifs with hI
  · simp only [cliffMul, cliffZ0, beta_zero_left, vx_zero]
    refine pe ?_ (vx_comm v w)
    rw [hI] at hc
    revert hc
    clear hx hy
    generalize cliffBeta v w = A
    generalize cliffBeta w v = B
    revert A B x1 y1
    decide
  · simp only [cliffMul]
    refine pe ?_ (vx_comm v w)
    simp only [Bool.not_eq_true] at hI
    rw [hI] at hc
    revert hc
    clear hx hy
    generalize cliffBeta v w = A
    generalize cliffBeta w v = B
    revert A B x1 y1
    decide

theorem no_section (b : Nat) (hb : 2 ≤ b) : ¬ ∃ s : (Fin b → Bool) → CliffElem b,
    (∀ v, IsEvenVec v → (s v).2 = v) ∧
    (∀ u v, IsEvenVec u → IsEvenVec v → s (vecXor u v) = cliffMul (s u) (s v)) := by
  rintro ⟨s, h1, h2⟩
  let v : Fin b → Bool := fun j => decide (j.val < 2)
  have hv : IsEvenVec v := par01 b hb
  have h0 : IsEvenVec (fun _ : Fin b => false) := par_zero b
  have hbeta : cliffBeta v v = true :=
    (beta_tail (fun k => decide (k < 2)) (fun k => decide (k < 2)) 2
      (fun k hk => by simp; omega) (fun k hk => by simp; omega) b hb).trans rfl
  have e1 := h2 v v hv hv
  rw [vx_self] at e1
  have e0 := h2 (fun _ => false) (fun _ => false) h0 h0
  rw [vx_zero] at e0
  have hs0 := h1 _ h0
  have hsv := h1 v hv
  have f0 := congrArg Prod.fst e0
  have f1 := congrArg Prod.fst e1
  simp only [cliffMul, hs0, hsv, beta_zero_left, hbeta] at f0 f1
  revert f0 f1
  generalize (s fun _ => false).1 = A
  generalize (s v).1 = B
  revert A B
  decide

theorem p4c (b : Nat) :
    (IsCliffEven (cliffOne b) ∧ IsCliffEven (cliffZ0 b) ∧
     (∀ x y : CliffElem b, IsCliffEven x → IsCliffEven y → IsCliffEven (cliffMul x y)) ∧
     (∀ x : CliffElem b, IsCliffEven x → IsCliffEven (cliffInv x))) ∧
    (∀ x y z : CliffElem b, cliffMul (cliffMul x y) z = cliffMul x (cliffMul y z)) ∧
    (∀ x : CliffElem b, cliffMul (cliffOne b) x = x ∧ cliffMul x (cliffOne b) = x) ∧
    (∀ x : CliffElem b, cliffMul (cliffInv x) x = cliffOne b ∧
      cliffMul x (cliffInv x) = cliffOne b) ∧
    (cliffZ0 b ≠ cliffOne b ∧ cliffMul (cliffZ0 b) (cliffZ0 b) = cliffOne b ∧
     ∀ x : CliffElem b, cliffMul (cliffZ0 b) x = cliffMul x (cliffZ0 b)) ∧
    (∀ x y : CliffElem b, (cliffMul x y).2 = vecXor x.2 y.2) ∧
    (∀ v : Fin b → Bool, IsEvenVec v → ∃ x : CliffElem b, IsCliffEven x ∧ x.2 = v) ∧
    (∀ x : CliffElem b, x.2 = (fun _ => false) ↔ x = cliffOne b ∨ x = cliffZ0 b) ∧
    (∀ x y : CliffElem b, IsCliffEven x → IsCliffEven y →
      cliffMul x y =
        if interParity x.2 y.2 then cliffMul (cliffZ0 b) (cliffMul y x)
        else cliffMul y x) ∧
    ((∀ x y : CliffElem b, IsCliffEven x → IsCliffEven y → cliffMul x y = cliffMul y x) ↔
      b ≤ 2) ∧
    (2 ≤ b → ¬ ∃ s : (Fin b → Bool) → CliffElem b,
      (∀ v, IsEvenVec v → (s v).2 = v) ∧
      (∀ u v, IsEvenVec u → IsEvenVec v → s (vecXor u v) = cliffMul (s u) (s v))) := by
  refine ⟨⟨par_zero b, par_zero b, fun x y hx hy => ?_, fun x hx => hx⟩, cliff_assoc,
    fun x => ⟨?_, ?_⟩, fun x => ⟨?_, ?_⟩, ⟨?_, ?_, fun x => ?_⟩, fun _ _ => rfl,
    fun v hv => ⟨(false, v), hv, rfl⟩, fun x => ?_, comm_formula, comm_iff b, no_section b⟩
  · show parityOf (vecXor x.2 y.2) = false
    rw [par_xor]
    have hx' : parityOf x.2 = false := hx
    have hy' : parityOf y.2 = false := hy
    rw [hx', hy']; rfl
  · obtain ⟨x1, v⟩ := x
    simp only [cliffMul, cliffOne, beta_zero_left, vx_zero, Bool.false_xor, Bool.xor_false]
    try rfl
  · obtain ⟨x1, v⟩ := x
    simp only [cliffMul, cliffOne, beta_zero_right, vx_zero', Bool.false_xor, Bool.xor_false]
    try rfl
  · obtain ⟨x1, v⟩ := x
    simp only [cliffMul, cliffInv, cliffOne, vx_self]
    refine pe ?_ rfl
    generalize cliffBeta v v = A
    revert A x1; decide
  · obtain ⟨x1, v⟩ := x
    simp only [cliffMul, cliffInv, cliffOne, vx_self]
    refine pe ?_ rfl
    generalize cliffBeta v v = A
    revert A x1; decide
  · intro h
    have h2 : (true : Bool) = false := congrArg Prod.fst h
    exact Bool.noConfusion h2
  · simp only [cliffMul, cliffZ0, cliffOne, beta_zero_left, vx_self, Prod.mk.injEq, and_true]
    rfl
  · obtain ⟨x1, v⟩ := x
    simp only [cliffMul, cliffZ0, beta_zero_left, beta_zero_right, vx_zero, vx_zero']
    refine pe ?_ rfl
    revert x1; decide
  · obtain ⟨x1, v⟩ := x
    constructor
    · intro h
      simp only at h
      subst h
      cases x1
      · left; rfl
      · right; rfl
    · rintro (h | h) <;> rw [h] <;> rfl

theorem q8 : ∃ x y : CliffElem 3,
    IsCliffEven x ∧ IsCliffEven y ∧
    cliffMul x x = cliffZ0 3 ∧
    cliffMul y y = cliffZ0 3 ∧
    cliffMul (cliffMul x y) (cliffMul x y) = cliffZ0 3 ∧
    cliffMul x y = cliffMul (cliffZ0 3) (cliffMul y x) := by
  refine ⟨(false, fun j => decide (j.val < 2)), (false, fun j => decide (0 < j.val)),
    rfl, rfl, ?_, ?_, ?_, ?_⟩ <;>
  exact Prod.ext rfl (funext fun j => by fin_cases j <;> rfl)

end OMA.P_mo_500775

open OMA.P_mo_500775 in
theorem OMA.solution : type_of% @OMA.S_mo_500775.main := by
  refine ⟨fun G L => p1a G L, fun G Gad I Gphi Gphi0 GadPhi0 => p1b G Gad I Gphi Gphi0 GadPhi0,
    fun parts hp => p2 parts hp, fun parts _ => ⟨p3a parts, fun hex => p3b parts hex⟩,
    fun b => ⟨p4h b, p4c b⟩, q8, spin_iff,
    fun parts => ⟨p5a parts, p5c parts, p5bd parts, spin_false parts⟩⟩
