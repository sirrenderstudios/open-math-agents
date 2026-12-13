-- Upstream: statements/mo-405856.lean (declaration OMA.S_mo_405856.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_405856
import Mathlib

open OMA.S_mo_405856

theorem OMA.solution : type_of% @OMA.S_mo_405856.main := by
  have core : ∀ (F : Type) [Field F] [Fintype F] [Fintype (EllipticModuli F)],
      (2 : F) ≠ 0 → (3 : F) ≠ 0 →
      (∑ C : EllipticModuli F, (1 : ℚ) / (ellipticClassAutCard F C : ℚ) =
        (Fintype.card F : ℚ)) ∧
      (Fintype.card (EllipticModuli F) =
        2 * Fintype.card F - 4 + Nat.gcd 4 (Fintype.card F - 1) +
          Nat.gcd 6 (Fintype.card F - 1)) := by
    intro F _ _ _ h2 h3
    classical
    have instX : Fintype (ShortWeierstrass F) := by
      unfold ShortWeierstrass; infer_instance
    let act : MulAction Fˣ (ShortWeierstrass F) :=
      { smul := fun u E => ⟨((u : F) ^ 4 * E.1.1, (u : F) ^ 6 * E.1.2), fun h0 =>
          E.2 ((mul_eq_zero.1 (show (u : F) ^ 12 * (4 * E.1.1 ^ 3 + 27 * E.1.2 ^ 2) = 0 by
            have h0' : 4 * ((u : F) ^ 4 * E.1.1) ^ 3 +
              27 * ((u : F) ^ 6 * E.1.2) ^ 2 = 0 := h0
            linear_combination h0')).resolve_left
              (pow_ne_zero 12 u.ne_zero))⟩
        one_smul := by
          intro E
          apply Subtype.ext
          show ((((1 : Fˣ) : F) ^ 4 * E.1.1, ((1 : Fˣ) : F) ^ 6 * E.1.2) : F × F) = E.1
          simp
        mul_smul := by
          intro u v E
          apply Subtype.ext
          show ((((u * v : Fˣ) : F) ^ 4 * E.1.1, ((u * v : Fˣ) : F) ^ 6 * E.1.2) : F × F) =
            ((u : F) ^ 4 * ((v : F) ^ 4 * E.1.1), (u : F) ^ 6 * ((v : F) ^ 6 * E.1.2))
          rw [Units.val_mul]
          congr 1 <;> ring }
    have hsmul : ∀ (u : Fˣ) (E : ShortWeierstrass F),
        (u • E).1 = ((u : F) ^ 4 * E.1.1, (u : F) ^ 6 * E.1.2) := fun _ _ => rfl
    obtain ⟨N, hN⟩ : ∃ N, N = Fintype.card F - 1 := ⟨_, rfl⟩
    have hq1 : 1 < Fintype.card F := Fintype.one_lt_card
    have hNcard : Nat.card Fˣ = N := by
      rw [Nat.card_units, Nat.card_eq_fintype_card, hN]
    obtain ⟨g4, hg4⟩ : ∃ g, g = Nat.gcd 4 N := ⟨_, rfl⟩
    obtain ⟨g6, hg6⟩ : ∃ g, g = Nat.gcd 6 N := ⟨_, rfl⟩
    rw [← hN, ← hg4, ← hg6]
    obtain ⟨m, hm⟩ : ∃ m : ShortWeierstrass F → EllipticModuli F,
        ∀ y, m y = Quotient.mk (ellipticIsoSetoid F) y := ⟨fun y => Quotient.mk _ y, fun _ => rfl⟩
    have hstab : ∀ E : ShortWeierstrass F,
        Nat.card (MulAction.stabilizer Fˣ E) = ellipticAutCard F E := by
      intro E
      unfold ellipticAutCard
      apply Nat.card_congr
      apply Equiv.subtypeEquivRight
      intro u
      rw [MulAction.mem_stabilizer_iff]
      constructor
      · intro h
        have := congrArg Subtype.val h
        rw [hsmul] at this
        exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
      · rintro ⟨h1, h2⟩
        apply Subtype.ext
        rw [hsmul]
        exact Prod.ext h1 h2
    have horb : ∀ E : ShortWeierstrass F,
        Nat.card {y : ShortWeierstrass F //
          m y =
            m E} * ellipticAutCard F E = N := by
      intro E
      have e : Nat.card {y : ShortWeierstrass F //
          m y =
            m E} = Nat.card (MulAction.orbit Fˣ E) := by
        apply Nat.card_congr
        apply Equiv.subtypeEquivRight
        intro y
        rw [hm, hm]
        constructor
        · intro h
          have h' : ellipticIso F E y := (ellipticIsoSetoid F).symm (Quotient.exact h)
          obtain ⟨u, hA, hB⟩ := h'
          exact MulAction.mem_orbit_iff.2 ⟨u, Subtype.ext (by
            rw [hsmul]; exact Prod.ext hA.symm hB.symm)⟩
        · intro h
          obtain ⟨u, hu⟩ := MulAction.mem_orbit_iff.1 h
          apply Quotient.sound
          apply (ellipticIsoSetoid F).symm
          show ellipticIso F E y
          have := congrArg Subtype.val hu
          rw [hsmul] at this
          exact ⟨u, (congrArg Prod.fst this).symm, (congrArg Prod.snd this).symm⟩
      have := Subgroup.card_mul_index (MulAction.stabilizer Fˣ E)
      rw [MulAction.index_stabilizer, ← Nat.card_coe_set_eq, hstab, hNcard] at this
      rw [e, mul_comm]; exact this
    have hcl : ∀ E : ShortWeierstrass F,
        ellipticClassAutCard F (m E) = ellipticAutCard F E :=
      fun E => by rw [hm]; rfl
    have hfiber : ∀ C : EllipticModuli F,
        (Finset.univ.filter (fun y : ShortWeierstrass F =>
          m y = C)).card *
          ellipticClassAutCard F C = N := by
      intro C
      obtain ⟨E, rfl⟩ : ∃ E, m E = C := by
        obtain ⟨E, hE⟩ := Quotient.exists_rep C
        exact ⟨E, (hm E).trans hE⟩
      have e1 : Nat.card {y : ShortWeierstrass F //
          m y =
            m E} =
          (Finset.univ.filter (fun y : ShortWeierstrass F =>
          m y =
            m E)).card := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      have h := horb E
      rw [e1] at h
      rw [hcl]
      exact h
    -- counting
    have h27 : (27 : F) ≠ 0 := by
      have : (27 : F) = 3 ^ 3 := by norm_num
      rw [this]; exact pow_ne_zero 3 h3
    have hφinj : Function.Injective (fun t : F => ((-3 * t ^ 2, 2 * t ^ 3) : F × F)) := by
      intro t t' h
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2'⟩ := h
      have e2 : t ^ 2 = t' ^ 2 := mul_left_cancel₀ (neg_ne_zero.2 h3) h1
      have e3 : t ^ 3 = t' ^ 3 := mul_left_cancel₀ h2 h2'
      by_cases ht : t' = 0
      · subst ht
        have : t ^ 2 = 0 := by rw [e2]; ring
        exact (pow_eq_zero_iff (by norm_num)).1 this
      · have : t * t' ^ 2 = t' * t' ^ 2 := by linear_combination e3 - t * e2
        exact mul_right_cancel₀ (pow_ne_zero 2 ht) this
    have hZ : Finset.univ.filter (fun p : F × F => 4 * p.1 ^ 3 + 27 * p.2 ^ 2 = 0) =
        Finset.univ.image (fun t : F => ((-3 * t ^ 2, 2 * t ^ 3) : F × F)) := by
      ext ⟨A, B⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Prod.mk.injEq]
      constructor
      · intro h
        by_cases hA : A = 0
        · subst hA
          have hB : B = 0 := by
            have : 27 * B ^ 2 = 0 := by linear_combination h
            rcases mul_eq_zero.1 this with h' | h'
            · exact absurd h' h27
            · exact (pow_eq_zero_iff (by norm_num)).1 h'
          exact ⟨0, by simp, by simp [hB]⟩
        · have hne : (2 * A) ≠ 0 := mul_ne_zero h2 hA
          obtain ⟨t, ht⟩ : ∃ t : F, t * (2 * A) = -3 * B :=
            ⟨-3 * B / (2 * A), div_mul_cancel₀ _ hne⟩
          refine ⟨t, ?_, ?_⟩
          · apply mul_right_cancel₀ (b := 4 * A ^ 2)
              (mul_ne_zero (by
                have : (4 : F) = 2 ^ 2 := by norm_num
                rw [this]; exact pow_ne_zero 2 h2) (pow_ne_zero 2 hA))
            linear_combination (-3) * (t * (2 * A) + (-3 * B)) * ht - h
          · apply mul_right_cancel₀ (b := 8 * A ^ 3)
              (mul_ne_zero (by
                have : (8 : F) = 2 ^ 3 := by norm_num
                rw [this]; exact pow_ne_zero 3 h2) (pow_ne_zero 3 hA))
            linear_combination 2 * ((t * (2 * A)) ^ 2 + (t * (2 * A)) * (-3 * B) +
              (-3 * B) ^ 2) * ht - 2 * B * h
      · rintro ⟨t, rfl, rfl⟩; ring
    have hD : (Finset.univ : Finset (ShortWeierstrass F)).image
        (fun x : ShortWeierstrass F => (x.1 : F × F)) =
        Finset.univ.filter (fun p : F × F => ¬ (4 * p.1 ^ 3 + 27 * p.2 ^ 2 = 0)) := by
      ext p
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · rintro ⟨x, rfl⟩; exact x.2
      · intro h; exact ⟨⟨p, h⟩, rfl⟩
    have hsum : ∀ g : F × F → ℕ,
        (∑ x : ShortWeierstrass F, g x.1) + ∑ t : F, g (-3 * t ^ 2, 2 * t ^ 3) =
          ∑ a : F, ∑ b : F, g (a, b) := by
      intro g
      have e0 : ∑ p : F × F, g p = ∑ a : F, ∑ b : F, g (a, b) := by
        rw [Fintype.sum_prod_type]
      have e1 : ∑ x : ShortWeierstrass F, g x.1 =
          ∑ p ∈ Finset.univ.filter (fun p : F × F => ¬ (4 * p.1 ^ 3 + 27 * p.2 ^ 2 = 0)),
            g p := by
        rw [← hD]
        exact (Finset.sum_image (f := g) (fun a _ b _ h => Subtype.ext h)).symm
      have e2 : ∑ t : F, g (-3 * t ^ 2, 2 * t ^ 3) =
          ∑ p ∈ Finset.univ.filter (fun p : F × F => 4 * p.1 ^ 3 + 27 * p.2 ^ 2 = 0),
            g p := by
        rw [hZ, Finset.sum_image (fun a _ b _ h => hφinj h)]
      rw [e1, e2, ← e0, add_comm]
      exact Finset.sum_filter_add_sum_filter_not _ _ _
    have hsplit : ∀ (f : F → ℕ) (v : ℕ), (∀ b, b ≠ 0 → f b = v) →
        ∑ b, f b = f 0 + N * v := by
      intro f v hf
      rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ 0)]
      congr 1
      rw [Finset.sum_congr rfl (fun b hb => hf b (Finset.ne_of_mem_erase hb)),
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        smul_eq_mul, hN]
    have hNpos : 0 < N := by omega
    have hqN : Fintype.card F = N + 1 := by omega
    have hXcard : Fintype.card (ShortWeierstrass F) = Fintype.card F * N := by
      have h := hsum (fun _ => 1)
      simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at h
      rw [hqN] at h ⊢
      nlinarith
    refine ⟨?_, ?_⟩
    · have hN0 : (N : ℚ) ≠ 0 := by exact_mod_cast hNpos.ne'
      have h1 : ∀ C : EllipticModuli F, (1 : ℚ) / (ellipticClassAutCard F C : ℚ) =
          (((Finset.univ.filter (fun y : ShortWeierstrass F =>
          m y = C)).card : ℕ) : ℚ) / N := by
        intro C
        have h := hfiber C
        have ha : (ellipticClassAutCard F C : ℚ) ≠ 0 := by
          intro h0
          have h0' : ellipticClassAutCard F C = 0 := by exact_mod_cast h0
          rw [h0', mul_zero] at h
          omega
        rw [div_eq_div_iff ha hN0]
        have hc : (((Finset.univ.filter (fun y : ShortWeierstrass F =>
          m y = C)).card : ℕ) : ℚ) *
            (ellipticClassAutCard F C : ℚ) = N := by exact_mod_cast h
        linarith
      have hcard : (Finset.univ : Finset (ShortWeierstrass F)).card =
          ∑ C : EllipticModuli F, (Finset.univ.filter (fun y : ShortWeierstrass F =>
          m y = C)).card :=
        Finset.card_eq_sum_card_fiberwise (fun x _ => Finset.mem_coe.2 (Finset.mem_univ _))
      rw [Finset.sum_congr rfl (fun C _ => h1 C), ← Finset.sum_div, ← Nat.cast_sum, ← hcard,
        Finset.card_univ, hXcard, Nat.cast_mul, mul_div_assoc, div_self hN0, mul_one]
    · obtain ⟨c, hc⟩ : ∃ c : F × F → ℕ, ∀ a b, c (a, b) =
          if a = 0 then (if b = 0 then 0 else g6) else (if b = 0 then g4 else 2) :=
        ⟨fun p => if p.1 = 0 then (if p.2 = 0 then 0 else g6) else
          (if p.2 = 0 then g4 else 2), fun a b => rfl⟩
      have hker : ∀ d : ℕ, Nat.card (powMonoidHom d : Fˣ →* Fˣ).ker = Nat.gcd d N := by
        intro d
        rw [IsCyclic.card_powMonoidHom_ker, hNcard, Nat.gcd_comm]
      have hpow : ∀ (u : Fˣ) (d : ℕ),
          u ∈ (powMonoidHom d : Fˣ →* Fˣ).ker ↔ (u : F) ^ d = 1 := by
        intro u d
        rw [MonoidHom.mem_ker, powMonoidHom_apply, Units.ext_iff, Units.val_pow_eq_pow_val,
          Units.val_one]
      have hac : ∀ (A B : F), 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 →
          Nat.card {u : Fˣ // (u : F) ^ 4 * A = A ∧ (u : F) ^ 6 * B = B} = c (A, B) := by
        intro A B h
        rw [hc]
        by_cases hA : A = 0
        · subst hA
          have hB : B ≠ 0 := by rintro rfl; exact h (by ring)
          rw [if_pos rfl, if_neg hB, hg6, ← hker 6]
          apply Nat.card_congr
          apply Equiv.subtypeEquivRight
          intro u
          rw [hpow]
          constructor
          · rintro ⟨_, h6⟩; exact mul_right_cancel₀ hB (by rw [h6, one_mul])
          · intro h6; exact ⟨by rw [mul_zero], by rw [h6, one_mul]⟩
        · by_cases hB : B = 0
          · subst hB
            rw [if_neg hA, if_pos rfl, hg4, ← hker 4]
            apply Nat.card_congr
            apply Equiv.subtypeEquivRight
            intro u
            rw [hpow]
            constructor
            · rintro ⟨h4, _⟩; exact mul_right_cancel₀ hA (by rw [h4, one_mul])
            · intro h4; exact ⟨by rw [h4, one_mul], by rw [mul_zero]⟩
          · rw [if_neg hA, if_neg hB, Nat.card_eq_two_iff]
            have hm1 : (1 : F) ≠ -1 := by
              intro h'; apply h2; linear_combination h'
            refine ⟨⟨1, by simp⟩, ⟨-1, by
              rw [Units.val_neg, Units.val_one]; constructor <;> ring⟩, ?_, ?_⟩
            · intro h'
              apply hm1
              have := congrArg (fun z => ((z.1 : Fˣ) : F)) h'
              simpa using this
            · ext ⟨u, hu4, hu6⟩
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true,
                Subtype.mk.injEq]
              have h4 : (u : F) ^ 4 = 1 := mul_right_cancel₀ hA (by rw [hu4, one_mul])
              have h6 : (u : F) ^ 6 = 1 := mul_right_cancel₀ hB (by rw [hu6, one_mul])
              have hsq : (u : F) * (u : F) = 1 := by
                have : (u : F) ^ 6 = (u : F) ^ 4 * ((u : F) * (u : F)) := by ring
                rw [h4, one_mul] at this
                exact this.symm.trans h6
              rcases mul_self_eq_one_iff.1 hsq with h | h
              · left; exact Units.ext h
              · right; exact Units.ext (by rw [h, Units.val_neg, Units.val_one])
      have hS1 : ∑ x : ShortWeierstrass F, c x.1 = Fintype.card (EllipticModuli F) * N := by
        rw [← Finset.sum_fiberwise Finset.univ m (fun x => c x.1)]
        have hin : ∀ C : EllipticModuli F, ∑ x ∈ Finset.univ.filter
            (fun y : ShortWeierstrass F =>
              m y = C), c x.1 = N := by
          intro C
          calc _ = ∑ x ∈ Finset.univ.filter (fun y : ShortWeierstrass F =>
              m y = C),
                ellipticClassAutCard F C :=
                Finset.sum_congr rfl (fun x hx => by
                  rw [← (Finset.mem_filter.1 hx).2, hcl]
                  exact (hac x.1.1 x.1.2 x.2).symm)
            _ = N := by rw [Finset.sum_const, smul_eq_mul]; exact hfiber C
        refine (Finset.sum_congr rfl (g := fun _ => N) (fun C _ => ?_)).trans ?_
        · exact hin C
        · rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      have hg := hsum c
      have hS_t : ∑ t : F, c (-3 * t ^ 2, 2 * t ^ 3) = N * 2 := by
        have h := hsplit (fun t => c (-3 * t ^ 2, 2 * t ^ 3)) 2 (fun t ht => by
          rw [hc, if_neg (mul_ne_zero (neg_ne_zero.2 h3) (pow_ne_zero 2 ht)),
            if_neg (mul_ne_zero h2 (pow_ne_zero 3 ht))])
        beta_reduce at h
        rw [h, hc]; simp
      have hS_b0 : ∑ b : F, c (0, b) = N * g6 := by
        have h := hsplit (fun b => c (0, b)) g6 (fun b hb => by
          rw [hc, if_pos rfl, if_neg hb])
        beta_reduce at h
        rw [h, hc]; simp
      have hS_b : ∀ a : F, a ≠ 0 → ∑ b : F, c (a, b) = g4 + N * 2 := by
        intro a ha
        have h := hsplit (fun b => c (a, b)) 2 (fun b hb => by
          rw [hc, if_neg ha, if_neg hb])
        beta_reduce at h
        rw [h, hc, if_neg ha, if_pos rfl]
      have hS_ab : ∑ a : F, ∑ b : F, c (a, b) = N * g6 + N * (g4 + N * 2) := by
        have h := hsplit (fun a => ∑ b : F, c (a, b)) (g4 + N * 2) hS_b
        beta_reduce at h
        rw [h, hS_b0]
      rw [hS1, hS_t, hS_ab] at hg
      obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
      have h' : (k + 1) * (Fintype.card (EllipticModuli F) + 2) =
          (k + 1) * (g6 + g4 + (k + 1) * 2) := by linear_combination hg
      have := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos k) h'
      omega
  have P1 : ∀ (F : Type) [Field F] [Fintype F], (2 : F) ≠ 0 → (3 : F) ≠ 0 →
      ellipticModuliCard F =
        2 * Fintype.card F - 4 + Nat.gcd 4 (Fintype.card F - 1) +
          Nat.gcd 6 (Fintype.card F - 1) := by
    intro F _ _ h2 h3
    classical
    have instX : Fintype (ShortWeierstrass F) := by
      unfold ShortWeierstrass; infer_instance
    haveI : Fintype (EllipticModuli F) := by
      unfold EllipticModuli; exact Quotient.fintype _
    unfold ellipticModuliCard
    rw [Nat.card_eq_fintype_card]
    exact (core F h2 h3).2
  have G : Nat.gcd 0 4 = 4 ∧ Nat.gcd 2 4 = 2 ∧ Nat.gcd 0 6 = 6 ∧ Nat.gcd 4 6 = 2 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num
  refine ⟨P1, ?_, fun F _ _ _ h2 h3 => (core F h2 h3).1, ?_⟩
  · intro F _ _ h2 h3
    have h := P1 F h2 h3
    have hq1 : 1 < Fintype.card F := Fintype.one_lt_card
    have e4 : Nat.gcd 4 (Fintype.card F - 1) = Nat.gcd ((Fintype.card F - 1) % 4) 4 :=
      Nat.gcd_rec 4 _
    have e6 : Nat.gcd 6 (Fintype.card F - 1) = Nat.gcd ((Fintype.card F - 1) % 6) 6 :=
      Nat.gcd_rec 6 _
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hq
      have a : (Fintype.card F - 1) % 4 = 0 := by omega
      have b : (Fintype.card F - 1) % 6 = 0 := by omega
      rw [h, e4, e6, a, b, G.1, G.2.2.1]; omega
    · intro hq
      have a : (Fintype.card F - 1) % 4 = 0 := by omega
      have b : (Fintype.card F - 1) % 6 = 4 := by omega
      rw [h, e4, e6, a, b, G.1, G.2.2.2]; omega
    · intro hq
      have a : (Fintype.card F - 1) % 4 = 2 := by omega
      have b : (Fintype.card F - 1) % 6 = 0 := by omega
      rw [h, e4, e6, a, b, G.2.1, G.2.2.1]; omega
    · intro hq
      have a : (Fintype.card F - 1) % 4 = 2 := by omega
      have b : (Fintype.card F - 1) % 6 = 4 := by omega
      rw [h, e4, e6, a, b, G.2.1, G.2.2.2]; omega
  · intro F _ _
    have hc0 : ((Fintype.card F : ℕ) : F) = 0 := Nat.cast_card_eq_zero F
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hq
      rw [hq] at hc0
      have h5 : (5 : F) = 0 := by exact_mod_cast hc0
      have h2 : (2 : F) ≠ 0 := by
        intro h; apply one_ne_zero (α := F); linear_combination h5 - 2 * h
      have h3 : (3 : F) ≠ 0 := by
        intro h; apply one_ne_zero (α := F); linear_combination 2 * h - h5
      rw [P1 F h2 h3, hq]; norm_num
    · intro hq
      rw [hq] at hc0
      have h5 : (7 : F) = 0 := by exact_mod_cast hc0
      have h2 : (2 : F) ≠ 0 := by
        intro h; apply one_ne_zero (α := F); linear_combination h5 - 3 * h
      have h3 : (3 : F) ≠ 0 := by
        intro h; apply one_ne_zero (α := F); linear_combination h5 - 2 * h
      rw [P1 F h2 h3, hq]; norm_num
    · intro hq
      rw [hq] at hc0
      have h5 : (11 : F) = 0 := by exact_mod_cast hc0
      have h2 : (2 : F) ≠ 0 := by
        intro h; apply one_ne_zero (α := F); linear_combination h5 - 5 * h
      have h3 : (3 : F) ≠ 0 := by
        intro h; apply one_ne_zero (α := F); linear_combination 4 * h - h5
      rw [P1 F h2 h3, hq]; norm_num
    · intro hq
      rw [hq] at hc0
      have h5 : (13 : F) = 0 := by exact_mod_cast hc0
      have h2 : (2 : F) ≠ 0 := by
        intro h; apply one_ne_zero (α := F); linear_combination h5 - 6 * h
      have h3 : (3 : F) ≠ 0 := by
        intro h; apply one_ne_zero (α := F); linear_combination h5 - 4 * h
      rw [P1 F h2 h3, hq]; norm_num
