-- Upstream: statements/mo-484138.lean (declaration OMA.S_mo_484138.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_484138
import Mathlib

open OMA.S_mo_484138

theorem OMA.solution : type_of% @OMA.S_mo_484138.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro A _ gr d hA hacyc
    obtain ⟨h1, hmul, hdd, hdeg, hleib⟩ := hA
    have hTneg : ∀ n : ℤ, n < 0 → truncLe0 A gr d n = gr n := fun n hn => by
      simp [truncLe0, hn]
    have hTpos : ∀ n : ℤ, 0 < n → truncLe0 A gr d n = ⊥ := fun n hn => by
      have h1 : ¬ n < 0 := by omega
      have h2 : n ≠ 0 := by omega
      simp [truncLe0, h1, h2]
    have hT0 : ∀ x, x ∈ truncLe0 A gr d 0 ↔ (x ∈ gr 0 ∧ d x = 0) := fun x => by
      unfold truncLe0
      rw [if_neg (lt_irrefl 0), if_pos rfl]
      exact Iff.rfl
    have hTle : ∀ n x, x ∈ truncLe0 A gr d n → x ∈ gr n := by
      intro n x hx
      rcases lt_trichotomy n 0 with h | h | h
      · rwa [hTneg n h] at hx
      · subst h; exact ((hT0 x).1 hx).1
      · rw [hTpos n h, AddSubgroup.mem_bot] at hx
        rw [hx]; exact zero_mem _
    have hd1 : d 1 = 0 := by
      have := hleib 0 1 1 h1
      simp at this
      exact this
    have hm00 : ∀ a b : A, a ∈ gr 0 → d a = 0 → b ∈ gr 0 → d b = 0 →
        a * b ∈ gr 0 ∧ d (a * b) = 0 := by
      intro a b ha hda hb hdb
      refine ⟨by simpa using hmul 0 0 a b ha hb, ?_⟩
      rw [hleib 0 a b ha, hda, hdb]; simp
    have hdm1 : ∀ y : A, y ∈ gr (-1) → d y ∈ gr 0 := by
      intro y hy
      simpa using hdeg (-1) y hy
    refine ⟨⟨?_, ?_, hdd, ?_, ?_⟩, ⟨fun n x hx => hTle n x hx, fun x => rfl⟩, ?_, ?_⟩
    · exact (hT0 1).2 ⟨h1, hd1⟩
    · intro m n a b ha hb
      have hab := hmul m n a b (hTle m a ha) (hTle n b hb)
      by_cases hm : 0 < m
      · rw [hTpos m hm, AddSubgroup.mem_bot] at ha
        rw [ha, zero_mul]; exact zero_mem _
      by_cases hn : 0 < n
      · rw [hTpos n hn, AddSubgroup.mem_bot] at hb
        rw [hb, mul_zero]; exact zero_mem _
      by_cases h : m + n < 0
      · rw [hTneg _ h]; exact hab
      · have hm0 : m = 0 := by omega
        have hn0 : n = 0 := by omega
        subst hm0; subst hn0
        rw [hT0] at ha hb
        rw [zero_add, hT0]
        exact hm00 a b ha.1 ha.2 hb.1 hb.2
    · intro n x hx
      rcases lt_trichotomy n (-1) with h | h | h
      · rw [hTneg n (by omega)] at hx
        rw [hTneg (n+1) (by omega)]; exact hdeg n x hx
      · subst h
        rw [hTneg (-1) (by omega)] at hx
        have e : (-1:ℤ) + 1 = 0 := by norm_num
        rw [e, hT0]
        exact ⟨hdm1 x hx, hdd x⟩
      · by_cases h0 : n = 0
        · subst h0
          rw [hT0] at hx
          rw [hx.2]; exact zero_mem _
        · rw [hTpos n (by omega), AddSubgroup.mem_bot] at hx
          rw [hx, map_zero]; exact zero_mem _
    · intro m a b ha
      exact hleib m a b (hTle m a ha)
    · intro n
      refine ⟨?_, ?_⟩
      · intro x hx hdx ⟨y', hy', hy'x⟩
        by_cases hn : 0 < n
        · rw [hTpos n hn, AddSubgroup.mem_bot] at hx
          exact ⟨0, zero_mem _, by rw [hx, map_zero]⟩
        · rw [hTneg (n-1) (by omega)]; exact ⟨y', hy', hy'x⟩
      · intro x' hx' hdx'
        by_cases hn : 0 < n
        · obtain ⟨y, hy, hyx⟩ := hacyc n (by omega) x' hx' hdx'
          exact ⟨0, zero_mem _, map_zero _, y, hy, by simp [hyx]⟩
        · refine ⟨x', ?_, hdx', 0, zero_mem _, by simp⟩
          by_cases h0 : n = 0
          · subst h0; exact (hT0 x').2 ⟨hx', hdx'⟩
          · rw [hTneg n (by omega)]; exact hx'
    · obtain ⟨Z0, hZ⟩ : ∃ Z0 : Subring A, ∀ x, x ∈ Z0 ↔ (x ∈ gr 0 ∧ d x = 0) :=
        ⟨{ carrier := {x | x ∈ gr 0 ∧ d x = 0}
           mul_mem' := fun {a b} ha hb => hm00 a b ha.1 ha.2 hb.1 hb.2
           one_mem' := ⟨h1, hd1⟩
           add_mem' := fun {a b} ha hb =>
             ⟨add_mem ha.1 hb.1, by rw [map_add, ha.2, hb.2, add_zero]⟩
           zero_mem' := ⟨zero_mem _, map_zero _⟩
           neg_mem' := fun {a} ha => ⟨neg_mem ha.1, by rw [map_neg, ha.2, neg_zero]⟩ },
         fun x => Iff.rfl⟩
      have hZ0 : ∀ x : Z0, (x : A) ∈ gr 0 ∧ d (x : A) = 0 := fun x => (hZ _).1 x.2
      obtain ⟨c, hc⟩ : ∃ c : RingCon Z0, ∀ x y : Z0,
          c x y ↔ ∃ u : A, u ∈ gr (-1) ∧ d u = (x : A) - (y : A) := by
        refine ⟨{ r := fun x y => ∃ u : A, u ∈ gr (-1) ∧ d u = (x : A) - (y : A)
                  iseqv := ⟨?_, ?_, ?_⟩
                  mul' := ?_
                  add' := ?_ }, fun x y => Iff.rfl⟩
        · intro x; exact ⟨0, zero_mem _, by simp⟩
        · rintro x y ⟨u, hu, h⟩
          exact ⟨-u, neg_mem hu, by rw [map_neg, h]; abel⟩
        · rintro x y z ⟨u, hu, h⟩ ⟨v, hv, h'⟩
          exact ⟨u + v, add_mem hu hv, by rw [map_add, h, h']; abel⟩
        · rintro w x y z ⟨u, hu, h⟩ ⟨v, hv, h'⟩
          have e1 : d (u * (y : A)) = d u * y := by
            have := hleib (-1) u y hu
            rw [(hZ0 y).2, mul_zero] at this
            simpa using this
          have e2 : d ((x : A) * v) = x * d v := by
            have := hleib 0 x v (hZ0 x).1
            rw [(hZ0 x).2, zero_mul] at this
            simpa using this
          refine ⟨u * y + x * v, add_mem (by simpa using hmul (-1) 0 u y hu (hZ0 y).1)
            (by simpa using hmul 0 (-1) x v (hZ0 x).1 hv), ?_⟩
          rw [map_add, e1, e2, h, h', Subring.coe_mul, Subring.coe_mul]
          noncomm_ring
        · rintro w x y z ⟨u, hu, h⟩ ⟨v, hv, h'⟩
          exact ⟨u + v, add_mem hu hv, by
            rw [map_add, h, h', Subring.coe_add, Subring.coe_add]; abel⟩
      refine ⟨Z0, c.Quotient, inferInstance, c.mk', ?_, ?_, ?_, ?_, ?_⟩
      · exact fun x => (hZ x).trans (hT0 x).symm
      · intro x y hy
        have hdy : d y ∈ Z0 := (hZ _).2 ⟨hdm1 y hy, hdd y⟩
        refine ⟨⟨d y, hdy⟩, rfl, ?_⟩
        exact (c.eq).2 ((hc _ _).2 ⟨y, hy, by simp⟩)
      · intro x hx
        have h0 : c x 0 := (c.eq).1 (hx.trans (map_zero c.mk').symm)
        obtain ⟨u, hu, h⟩ := (hc _ _).1 h0
        exact ⟨u, hu, by simpa using h⟩
      · intro h
        exact c.mk'_surjective h
      · intro n hn
        refine ⟨?_, ?_⟩
        · intro x hx hdx
          by_cases h : 0 < n
          · rw [hTpos n h, AddSubgroup.mem_bot] at hx
            exact ⟨0, zero_mem _, by rw [hx, map_zero]⟩
          · rw [hTneg n (by omega)] at hx
            rw [hTneg (n-1) (by omega)]
            exact hacyc n hn x hx hdx
        · intro x hx _
          have h0 : x = 0 := by simpa [concDeg0, hn] using hx
          exact ⟨0, zero_mem _, by simp [h0]⟩
  · refine ⟨ℤ, inferInstance, fun _ => ⊤, 0, ?_, ?_, ?_⟩
    · refine ⟨AddSubgroup.mem_top _, fun _ _ _ _ _ _ => AddSubgroup.mem_top _, fun _ => rfl,
        fun _ _ _ => AddSubgroup.mem_top _, ?_⟩
      intro m a b _
      simp
    · intro h
      obtain ⟨y, _, hy⟩ := h 1 (AddSubgroup.mem_top _) rfl
      simp at hy
    · intro H0 _ φ hφ hiso
      have h0 : φ 1 = 0 := by
        have := hφ.1 1 1 (AddSubgroup.mem_top _)
        unfold concDeg0 at this
        rw [if_neg one_ne_zero] at this
        exact (AddSubgroup.mem_bot).1 this
      obtain ⟨y, _, hy⟩ := hiso.1 1 (AddSubgroup.mem_top _) rfl
        ⟨0, zero_mem _, by rw [h0]; rfl⟩
      simp at hy
  · intro R _ B C _ _ _ _ dB dC p σ hB hC hp hσ ⟨s, hs⟩
    refine ⟨fun n c hc => ⟨s n c, by
        have := hs n c
        rw [hc, map_zero, add_zero] at this
        exact this⟩,
      fun n => (dB n).comp ((σ n).comp (s n)) + (σ (n+1)).comp ((s (n+1)).comp (dC (n+1))),
      ?_, ?_⟩
    · intro n c
      simp only [LinearMap.add_apply, LinearMap.comp_apply, map_add]
      rw [hp, hσ, hσ]
      exact hs n c
    · intro n c
      simp only [LinearMap.add_apply, LinearMap.comp_apply, map_add]
      rw [hB, hC]
      simp
