-- Upstream: statements/mo-254615.lean (declaration OMA.S_mo_254615.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_254615
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_254615.main := by
  intro n hn
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  have hN : ((Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter fun p : ℕ × ℕ => p.1 * p.2 = n) =
      n.divisorsAntidiagonal := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
      Nat.mem_divisorsAntidiagonal]
    constructor
    · rintro ⟨-, h⟩; exact ⟨h, hn.ne'⟩
    · rintro ⟨h, -⟩
      have ha : 0 < a := Nat.pos_of_ne_zero (by rintro rfl; rw [zero_mul] at h; omega)
      have hb : 0 < b := Nat.pos_of_ne_zero (by rintro rfl; rw [mul_zero] at h; omega)
      exact ⟨⟨⟨ha, Nat.le_of_dvd hn ⟨b, h.symm⟩⟩, hb, Nat.le_of_dvd hn ⟨a, by rw [← h, mul_comm]⟩⟩, h⟩
  have hc : n.divisorsAntidiagonal.card = n.divisors.card := by
    rw [← Nat.map_div_right_divisors, Finset.card_map]
  refine ⟨by rw [hN, hc], ?_⟩
  let f : ℕ × ℕ ↪ ℤ × ℤ := ⟨fun p => ((p.1 : ℤ), (p.2 : ℤ)), fun p q h => by
    simp only [Prod.ext_iff] at h ⊢; omega⟩
  let g : ℕ × ℕ ↪ ℤ × ℤ := ⟨fun p => (-(p.1 : ℤ), -(p.2 : ℤ)), fun p q h => by
    simp only [Prod.ext_iff] at h ⊢; omega⟩
  have hZ : ((Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n).filter
      fun p : ℤ × ℤ => p.1 * p.2 = (n : ℤ)) =
      n.divisorsAntidiagonal.map f ∪ n.divisorsAntidiagonal.map g := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_union,
      Finset.mem_map, Nat.mem_divisorsAntidiagonal, f, g, Function.Embedding.coeFn_mk,
      Prod.mk.injEq, Prod.exists]
    constructor
    · rintro ⟨-, h⟩
      rcases lt_trichotomy a 0 with ha | rfl | ha
      · have hb : b < 0 := by nlinarith
        right
        refine ⟨(-a).toNat, (-b).toNat, ⟨?_, hn.ne'⟩, Prod.ext (by show -(((-a).toNat : ℕ) : ℤ) = a; omega) (by show -(((-b).toNat : ℕ) : ℤ) = b; omega)⟩
        have : (((-a).toNat * (-b).toNat : ℕ) : ℤ) = n := by
          push_cast [Int.toNat_of_nonneg (by omega : 0 ≤ -a), Int.toNat_of_nonneg (by omega : 0 ≤ -b)]
          linear_combination h
        exact_mod_cast this
      · rw [zero_mul] at h; omega
      · have hb : 0 < b := by nlinarith
        left
        refine ⟨a.toNat, b.toNat, ⟨?_, hn.ne'⟩, Prod.ext (by show ((a.toNat : ℕ) : ℤ) = a; omega) (by show ((b.toNat : ℕ) : ℤ) = b; omega)⟩
        have : ((a.toNat * b.toNat : ℕ) : ℤ) = n := by
          push_cast [Int.toNat_of_nonneg ha.le, Int.toNat_of_nonneg hb.le]
          exact h
        exact_mod_cast this
    · rintro (⟨x, y, ⟨h, -⟩, he⟩ | ⟨x, y, ⟨h, -⟩, he⟩)
      · have he' : ((x : ℤ), (y : ℤ)) = (a, b) := he
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj he'
        have hx : 0 < x := Nat.pos_of_ne_zero (by rintro rfl; rw [zero_mul] at h; omega)
        have hy : 0 < y := Nat.pos_of_ne_zero (by rintro rfl; rw [mul_zero] at h; omega)
        have h' : (x : ℤ) * y = n := by exact_mod_cast h
        have hx' : (1 : ℤ) ≤ x := by exact_mod_cast hx
        have hy' : (1 : ℤ) ≤ y := by exact_mod_cast hy
        exact ⟨⟨⟨by omega, by nlinarith⟩, by omega, by nlinarith⟩, h'⟩
      · have he' : (-(x : ℤ), -(y : ℤ)) = (a, b) := he
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj he'
        have hx : 0 < x := Nat.pos_of_ne_zero (by rintro rfl; rw [zero_mul] at h; omega)
        have hy : 0 < y := Nat.pos_of_ne_zero (by rintro rfl; rw [mul_zero] at h; omega)
        have h' : (x : ℤ) * y = n := by exact_mod_cast h
        have hx' : (1 : ℤ) ≤ x := by exact_mod_cast hx
        have hy' : (1 : ℤ) ≤ y := by exact_mod_cast hy
        exact ⟨⟨⟨by nlinarith, by omega⟩, by nlinarith, by omega⟩, by rw [neg_mul_neg]; exact h'⟩
  have hd : Disjoint (n.divisorsAntidiagonal.map f) (n.divisorsAntidiagonal.map g) := by
    rw [Finset.disjoint_left]
    rintro p h1 h2
    simp only [Finset.mem_map, f, g, Function.Embedding.coeFn_mk] at h1 h2
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := h1
    obtain ⟨⟨u, v⟩, -, he⟩ := h2
    rw [Nat.mem_divisorsAntidiagonal] at hxy
    have hx : 0 < x := Nat.pos_of_ne_zero (by rintro rfl; rw [zero_mul] at hxy; omega)
    have he' : (-(u : ℤ), -(v : ℤ)) = ((x : ℤ), (y : ℤ)) := he
    obtain ⟨e1, -⟩ := Prod.mk.inj he'
    omega
  rw [hZ, Finset.card_union_of_disjoint hd, Finset.card_map, Finset.card_map, hc]
  omega
