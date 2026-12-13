-- Upstream: statements/mo-468605.lean (declaration OMA.S_mo_468605.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_468605
import Mathlib

open OMA.S_mo_468605

theorem OMA.aux1 {G H : Type} [AddCommGroup G] [AddCommGroup H] (f : G →+ H) (p : ℕ) (z : G) :
    f (altSign p z) = altSign p (f z) := by
  unfold altSign; split_ifs
  · rfl
  · exact map_neg f z

theorem OMA.aux2 {G : Type} [AddCommGroup G] (p : ℕ) (z : G) :
    altSign (p+1) z = - altSign p z := by
  unfold altSign
  rcases Nat.mod_two_eq_zero_or_one p with h | h
  · have h' : ¬ ((p+1) % 2 = 0) := by omega
    rw [if_neg h', if_pos h]
  · have h' : (p+1) % 2 = 0 := by omega
    have h'' : ¬ (p % 2 = 0) := by omega
    rw [if_pos h', if_neg h'', neg_neg]

theorem OMA.aux3 {G : Type} [AddCommGroup G] (p : ℕ) (z : G) :
    altSign p (altSign p z) = z := by
  unfold altSign; split_ifs
  · rfl
  · exact neg_neg z

def OMA.aux4 (A : ℕ → ℕ → Type) [∀ p q, AddCommGroup (A p q)]
    (dh : ∀ p q, A (p + 1) q →+ A p q) (dv : ∀ p q, A p (q + 1) →+ A p q) :
    ∀ q p, A p q → Prop
  | 0, _, _ => True
  | q+1, p, a => ∃ a1 : A (p+1) q, dh p q a1 = dv p q a ∧ OMA.aux4 A dh dv q (p+1) a1

theorem OMA.aux7 {C : ℕ → Type} [∀ n, AddCommGroup (C n)] {d : ∀ n, C (n + 1) →+ C n}
    (hC : ∀ n (x : C (n + 2)), d n (d (n + 1) x) = 0) (m : ℕ) (x : C (m+1)) :
    IsCycleAt C d m (d m x) := by
  cases m with
  | zero => trivial
  | succ k => exact hC k x

theorem OMA.aux5 (A : ℕ → ℕ → Type) [∀ p q, AddCommGroup (A p q)]
    (dh : ∀ p q, A (p + 1) q →+ A p q) (dv : ∀ p q, A p (q + 1) →+ A p q) (c : ℕ)
    (hdh : ∀ p q (x : A (p + 2) q), dh p q (dh (p + 1) q x) = 0)
    (hcomm : ∀ p q (x : A (p + 1) (q + 1)), dh p q (dv (p + 1) q x) = dv p q (dh p (q + 1) x))
    (hac : ∀ p q, q < c → IsAcyclicAt (A p) (dv p) q) :
    ∀ q, q < c → ∀ p (a : A p q), OMA.aux4 A dh dv q p a →
      ∃ (c' : A p (q+1)) (e : A (p+1) q), a = dv p q c' + dh p q e := by
  intro q
  induction q with
  | zero =>
    intro hq p a _
    obtain ⟨y, hy⟩ := hac p 0 hq a trivial
    exact ⟨y, 0, by rw [hy, map_zero, add_zero]⟩
  | succ q ih =>
    intro hq p a hT
    obtain ⟨a1, h1, hT1⟩ := hT
    obtain ⟨c1, e1, hce⟩ := ih (by omega) (p+1) a1 hT1
    have hcyc : dv p q (a - dh p (q+1) c1) = 0 := by
      rw [map_sub, ← hcomm, ← h1, hce, map_add, hdh, add_zero, sub_self]
    obtain ⟨y, hy⟩ := hac p (q+1) hq _ hcyc
    exact ⟨y, c1, by rw [hy]; abel⟩

theorem OMA.aux6 (A : ℕ → ℕ → Type) [∀ p q, AddCommGroup (A p q)]
    (dh : ∀ p q, A (p + 1) q →+ A p q) (dv : ∀ p q, A p (q + 1) →+ A p q)
    (hdv : ∀ p q (x : A p (q + 2)), dv p q (dv p (q + 1) x) = 0)
    (hcomm : ∀ p q (x : A (p + 1) (q + 1)), dh p q (dv (p + 1) q x) = dv p q (dh p (q + 1) x))
    (hex4 : ∀ p q (a : A (p + 1) q), dh p q a = 0 → ∃ a' : A (p + 2) q, dh (p + 1) q a' = a) :
    ∀ q p (a : A (p+1) q), IsCycleAt (A p) (dv p) q (dh p q a) → OMA.aux4 A dh dv q (p+1) a := by
  intro q
  induction q with
  | zero => intro p a _; trivial
  | succ q ih =>
    intro p a hc
    have h0 : dh p q (dv (p+1) q a) = 0 := by rw [hcomm]; exact hc
    obtain ⟨a1, ha1⟩ := hex4 p q _ h0
    refine ⟨a1, ha1, ih (p+1) a1 ?_⟩
    rw [ha1]
    exact OMA.aux7 (C := A (p+1)) (d := dv (p+1)) (fun q x => hdv (p+1) q x) q a

theorem OMA.aux8 (A : ℕ → ℕ → Type) [∀ p q, AddCommGroup (A p q)]
    (dh : ∀ p q, A (p + 1) q →+ A p q) (dv : ∀ p q, A p (q + 1) →+ A p q)
    (B : ℕ → Type) [∀ q, AddCommGroup (B q)]
    (dB : ∀ q, B (q + 1) →+ B q) (ε : ∀ q, A 0 q →+ B q) (c : ℕ)
    (hdh : ∀ p q (x : A (p + 2) q), dh p q (dh (p + 1) q x) = 0)
    (hdv : ∀ p q (x : A p (q + 2)), dv p q (dv p (q + 1) x) = 0)
    (hcomm : ∀ p q (x : A (p + 1) (q + 1)), dh p q (dv (p + 1) q x) = dv p q (dh p (q + 1) x))
    (hε : ∀ q (x : A 0 (q + 1)), ε q (dv 0 q x) = dB q (ε (q + 1) x))
    (hex1 : ∀ q (b : B q), ∃ a : A 0 q, ε q a = b)
    (hex2 : ∀ q (a : A 1 q), ε q (dh 0 q a) = 0)
    (hex3 : ∀ q (a : A 0 q), ε q a = 0 → ∃ a' : A 1 q, dh 0 q a' = a)
    (hex4 : ∀ p q (a : A (p + 1) q), dh p q a = 0 → ∃ a' : A (p + 2) q, dh (p + 1) q a' = a)
    (hac : ∀ p q, q < c → IsAcyclicAt (A p) (dv p) q)
    (n : ℕ) (hn : n < c) : IsAcyclicAt B dB n := by
  intro b hb
  obtain ⟨a, ha⟩ := hex1 n b
  have hT : OMA.aux4 A dh dv n 0 a := by
    cases n with
    | zero => trivial
    | succ q =>
      have h0 : ε q (dv 0 q a) = 0 := by rw [hε, ha]; exact hb
      obtain ⟨a1, ha1⟩ := hex3 q _ h0
      refine ⟨a1, ha1, OMA.aux6 A dh dv hdv hcomm hex4 q 0 a1 ?_⟩
      rw [ha1]
      exact OMA.aux7 (C := A 0) (d := dv 0) (fun q x => hdv 0 q x) q a
  obtain ⟨c', e, hce⟩ := OMA.aux5 A dh dv c hdh hcomm hac n hn 0 a hT
  exact ⟨ε (n+1) c', by rw [← hε, ← ha, hce, map_add, hex2, add_zero]⟩

theorem OMA.aux9 (A : ℕ → ℕ → Type) [∀ p q, AddCommGroup (A p q)]
    (dh : ∀ p q, A (p + 1) q →+ A p q) (dv : ∀ p q, A p (q + 1) →+ A p q) (c : ℕ)
    (hdh : ∀ p q (x : A (p + 2) q), dh p q (dh (p + 1) q x) = 0)
    (hcomm : ∀ p q (x : A (p + 1) (q + 1)), dh p q (dv (p + 1) q x) = dv p q (dh p (q + 1) x))
    (hac : ∀ p q, q < c → IsAcyclicAt (A p) (dv p) q)
    (n : ℕ) (hn : n < c) : IsAcyclicAt (Tot A) (dTot A dh dv) n := by
  intro x hcyc
  have hx : ∀ p q (h : p + q + 1 = n),
      dh p q (x ⟨(p+1,q), (by show p + 1 + q = n; omega)⟩) +
        altSign p (dv p q (x ⟨(p,q+1), (by show p + (q + 1) = n; omega)⟩)) = 0 := by
    intro p q h
    cases n with
    | zero => omega
    | succ n' => exact congrFun hcyc ⟨(p,q), (by show p + q = n'; omega)⟩
  have main : ∀ Q, ∃ y : ∀ p q, A p q, ∀ p q (h : p + q = n), q < Q →
      dh p q (y (p+1) q) + altSign p (dv p q (y p (q+1))) = x ⟨(p,q), h⟩ := by
    intro Q
    induction Q with
    | zero => exact ⟨fun _ _ => 0, fun p q h hq => absurd hq (Nat.not_lt_zero _)⟩
    | succ Q ih =>
      obtain ⟨y, hy⟩ := ih
      by_cases hQ : n < Q
      · exact ⟨y, fun p q h hq => hy p q h (by omega)⟩
      · obtain ⟨p0, hp0⟩ : ∃ p0, p0 + Q = n := ⟨n - Q, by omega⟩
        have hr : IsCycleAt (A p0) (dv p0) Q (x ⟨(p0, Q), hp0⟩ - dh p0 Q (y (p0+1) Q)) := by
          cases Q with
          | zero => trivial
          | succ m =>
            show dv p0 m (x ⟨(p0, m+1), hp0⟩ - dh p0 (m+1) (y (p0+1) (m+1))) = 0
            have E1 := hy (p0+1) m (by omega) (by omega)
            have cyc := hx p0 m (by omega)
            have e1 := eq_sub_of_add_eq' E1
            have e2 := congrArg (dh p0 m) e1
            rw [OMA.aux1, map_sub, hdh, sub_zero, OMA.aux2] at e2
            rw [← e2] at cyc
            have e3 := neg_add_eq_zero.1 cyc
            have e4 := congrArg (altSign p0) e3
            rw [OMA.aux3, OMA.aux3] at e4
            rw [map_sub, ← hcomm, e4, sub_self]
        obtain ⟨w, hw⟩ := hac p0 Q (by omega) _ hr
        obtain ⟨y', hy'⟩ : ∃ y' : ∀ p q, A p q,
            y' = Function.update y p0 (Function.update (y p0) (Q+1) (altSign p0 w)) := ⟨_, rfl⟩
        have hy1 : ∀ p q, q ≠ Q+1 → y' p q = y p q := by
          intro p q hq
          rw [hy']
          by_cases hp : p = p0
          · subst hp; rw [Function.update_self, Function.update_of_ne hq]
          · rw [Function.update_of_ne hp]
        have hy2 : y' p0 (Q+1) = altSign p0 w := by
          rw [hy', Function.update_self, Function.update_self]
        refine ⟨y', fun p q h hq => ?_⟩
        by_cases hq' : q < Q
        · rw [hy1 (p+1) q (by omega), hy1 p (q+1) (by omega)]; exact hy p q h hq'
        · have hqQ : q = Q := by omega
          subst hqQ
          have hp : p = p0 := by omega
          subst hp
          rw [hy1 (p+1) q (by omega), hy2, OMA.aux1, OMA.aux3, hw]
          abel
  obtain ⟨y, hy⟩ := main (n+1)
  refine ⟨fun pq => y pq.1.1 pq.1.2, funext fun pq => ?_⟩
  obtain ⟨⟨p, q⟩, h⟩ := pq
  have h' : p + q = n := h
  exact hy p q h' (by omega)

theorem OMA.aux11 {C : ℕ → Type} [∀ n, AddCommGroup (C n)] {d : ∀ n, C (n + 1) →+ C n}
    {n : ℕ} {x : C n} (h : IsRelCycleAt C d (fun _ => ⊥) n x) : IsCycleAt C d n x := by
  cases n with
  | zero => trivial
  | succ m => exact AddSubgroup.mem_bot.1 h

theorem OMA.aux15 {C : ℕ → Type} [∀ n, AddCommGroup (C n)] {d : ∀ n, C (n + 1) →+ C n}
    (K : ∀ n, AddSubgroup (C n))
    {n : ℕ} {x : C n} (h : IsCycleAt C d n x) : IsRelCycleAt C d K n x := by
  cases n with
  | zero => trivial
  | succ m =>
    show d m x ∈ K m
    rw [(h : d m x = 0)]; exact zero_mem _

theorem OMA.aux16 {C : ℕ → Type} [∀ n, AddCommGroup (C n)] {d : ∀ n, C (n + 1) →+ C n}
    (hC : ∀ n (x : C (n + 2)), d n (d (n + 1) x) = 0)
    {n : ℕ} {x : C n} (y : C (n+1)) (h : IsCycleAt C d n x) : IsCycleAt C d n (x - d n y) := by
  cases n with
  | zero => trivial
  | succ m =>
    show d m (x - d (m+1) y) = 0
    rw [map_sub, hC, sub_zero]; exact h

theorem OMA.aux17 {C : ℕ → Type} [∀ n, AddCommGroup (C n)] {d : ∀ n, C (n + 1) →+ C n}
    (K Kp : ∀ n, AddSubgroup (C n)) (hle : ∀ n, Kp n ≤ K n)
    {n : ℕ} {x : C n} (h : IsRelCycleAt C d Kp n x) : IsRelCycleAt C d K n x := by
  cases n with
  | zero => trivial
  | succ m => exact hle m h

theorem OMA.aux10 (C : ℕ → Type) [∀ n, AddCommGroup (C n)] (d : ∀ n, C (n + 1) →+ C n)
    (C' : ℕ → Type) [∀ n, AddCommGroup (C' n)] (d' : ∀ n, C' (n + 1) →+ C' n)
    (f : ∀ n, C n →+ C' n)
    (K Kp : ∀ n, AddSubgroup (C n)) (K' Kp' : ∀ n, AddSubgroup (C' n))
    (hC : ∀ n (x : C (n + 2)), d n (d (n + 1) x) = 0)
    (hC' : ∀ n (x : C' (n + 2)), d' n (d' (n + 1) x) = 0)
    (hf : ∀ n (x : C (n + 1)), f n (d n x) = d' n (f (n + 1) x))
    (hle : ∀ n, Kp n ≤ K n) (hle' : ∀ n, Kp' n ≤ K' n)
    (hfK : ∀ n (x : C n), x ∈ K n → f n x ∈ K' n)
    (hfKp : ∀ n (x : C n), x ∈ Kp n → f n x ∈ Kp' n)
    (hgr : ∀ n, IsSubquotHIsoAt C d K Kp C' d' K' Kp' f n)
    (hq : ∀ n, IsSubquotHIsoAt C d (fun _ => ⊤) K C' d' (fun _ => ⊤) K' f n) :
    ∀ n, IsSubquotHIsoAt C d (fun _ => ⊤) Kp C' d' (fun _ => ⊤) Kp' f n := by
  unfold IsSubquotHIsoAt at hgr hq ⊢
  intro n
  constructor
  · intro x _ hx hyp
    obtain ⟨y', _, hy'⟩ := hyp
    have hxK : IsRelCycleAt C d K n x := OMA.aux17 K Kp hle hx
    obtain ⟨y1, _, hy1⟩ := (hq n).1 x (AddSubgroup.mem_top _) hxK
      ⟨y', AddSubgroup.mem_top _, hle' n hy'⟩
    have hv' : IsRelCycleAt C' d' K' (n+1) (y' - f (n+1) y1) := by
      show d' n (y' - f (n+1) y1) ∈ K' n
      have e : d' n (y' - f (n+1) y1) = f n (x - d n y1) - (f n x - d' n y') := by
        rw [map_sub, map_sub, ← hf n y1]; abel
      rw [e]; exact (K' n).sub_mem (hfK n _ hy1) (hle' n hy')
    obtain ⟨v, _, hv, t', _, ht'⟩ := (hq (n+1)).2 _ (AddSubgroup.mem_top _) hv'
    have hv1 : d n v ∈ K n := hv
    have hu2 : x - d n (y1 + v) ∈ K n := by
      rw [map_add, ← sub_sub]; exact (K n).sub_mem hy1 hv1
    have hu2c : IsRelCycleAt C d Kp n (x - d n (y1 + v)) := by
      cases n with
      | zero => trivial
      | succ m =>
        show d m (x - d (m+1) (y1+v)) ∈ Kp m
        rw [map_sub, hC, sub_zero]; exact hx
    have hb : f n (x - d n (y1 + v)) -
        d' n (y' - f (n+1) y1 - f (n+1) v - d' (n+1) t') ∈ Kp' n := by
      have e : f n (x - d n (y1 + v)) - d' n (y' - f (n+1) y1 - f (n+1) v - d' (n+1) t')
          = f n x - d' n y' := by
        simp only [map_sub, map_add, hf n, hC' n]; abel
      rw [e]; exact hy'
    obtain ⟨y2, hy2K, hy2⟩ := (hgr n).1 _ hu2 hu2c ⟨_, ht', hb⟩
    refine ⟨y1 + v + y2, AddSubgroup.mem_top _, ?_⟩
    have e : x - d n (y1 + v + y2) = x - d n (y1 + v) - d n y2 := by
      rw [map_add (d n) (y1+v) y2]; abel
    rw [e]; exact hy2
  · intro x' _ hx'
    cases n with
    | zero =>
      obtain ⟨x1, _, _, y1', _, hz⟩ := (hq 0).2 x' (AddSubgroup.mem_top _) trivial
      obtain ⟨w, hwK, _, y2', hy2K, hw⟩ := (hgr 0).2 _ hz trivial
      refine ⟨x1 + w, AddSubgroup.mem_top _, trivial, y1' + y2', AddSubgroup.mem_top _, ?_⟩
      have e : x' - f 0 (x1 + w) - d' 0 (y1' + y2')
          = x' - f 0 x1 - d' 0 y1' - f 0 w - d' 0 y2' := by
        simp only [map_add]; abel
      rw [e]; exact hw
    | succ m =>
      have hx'' : d' m x' ∈ Kp' m := hx'
      obtain ⟨x1, _, hx1, y1', _, hz⟩ := (hq (m+1)).2 x' (AddSubgroup.mem_top _) (hle' m hx'')
      have hx1' : d m x1 ∈ K m := hx1
      have hcyc1 : IsRelCycleAt C d Kp m (d m x1) := OMA.aux15 Kp (OMA.aux7 hC m x1)
      have hb1 : f m (d m x1) - d' m (-(x' - f (m+1) x1 - d' (m+1) y1')) ∈ Kp' m := by
        have e : f m (d m x1) - d' m (-(x' - f (m+1) x1 - d' (m+1) y1')) = d' m x' := by
          simp only [map_neg, map_sub, hf m, hC' m]; abel
        rw [e]; exact hx''
      obtain ⟨y, hyK, hy⟩ := (hgr m).1 _ hx1' hcyc1 ⟨_, (K' (m+1)).neg_mem hz, hb1⟩
      have hz2 : x' - f (m+1) (x1 - y) - d' (m+1) y1' ∈ K' (m+1) := by
        have e : x' - f (m+1) (x1 - y) - d' (m+1) y1'
            = (x' - f (m+1) x1 - d' (m+1) y1') + f (m+1) y := by
          simp only [map_sub]; abel
        rw [e]; exact (K' (m+1)).add_mem hz (hfK _ _ hyK)
      have hz2c : IsRelCycleAt C' d' Kp' (m+1) (x' - f (m+1) (x1 - y) - d' (m+1) y1') := by
        show d' m (x' - f (m+1) (x1 - y) - d' (m+1) y1') ∈ Kp' m
        have e : d' m (x' - f (m+1) (x1 - y) - d' (m+1) y1')
            = d' m x' - f m (d m x1 - d m y) := by
          simp only [map_sub, hC' m, hf m]; abel
        rw [e]; exact (Kp' m).sub_mem hx'' (hfKp _ _ hy)
      obtain ⟨w, hwK, hwc, y2', hy2K, hw⟩ := (hgr (m+1)).2 _ hz2 hz2c
      have hwc' : d m w ∈ Kp m := hwc
      refine ⟨x1 - y + w, AddSubgroup.mem_top _, ?_, y1' + y2', AddSubgroup.mem_top _, ?_⟩
      · show d m (x1 - y + w) ∈ Kp m
        rw [map_add, map_sub]; exact (Kp m).add_mem hy hwc'
      · have e : x' - f (m+1) (x1 - y + w) - d' (m+1) (y1' + y2')
            = x' - f (m+1) (x1 - y) - d' (m+1) y1' - f (m+1) w - d' (m+1) y2' := by
          simp only [map_add]; abel
        rw [e]; exact hw

theorem OMA.aux13 (C : ℕ → Type) [∀ n, AddCommGroup (C n)] (d : ∀ n, C (n + 1) →+ C n)
    (K : ∀ n, AddSubgroup (C n))
    (hC : ∀ n (x : C (n + 2)), d n (d (n + 1) x) = 0) (q : ℕ)
    (hcur : ∀ q', q' ≤ q → IsSubAcyclicAt C d K q') :
    IsSubquotHIsoAt C d (fun _ => ⊤) (fun _ => ⊥) C d (fun _ => ⊤) K
      (fun _ => AddMonoidHom.id _) q := by
  unfold IsSubquotHIsoAt
  constructor
  · intro x _ hx hyp
    obtain ⟨y', _, hy'⟩ := hyp
    have hy'' : x - d q y' ∈ K q := hy'
    have hc : IsCycleAt C d q (x - d q y') := OMA.aux16 hC y' (OMA.aux11 hx)
    obtain ⟨y2, _, hy2⟩ := hcur q le_rfl _ hy'' hc
    refine ⟨y' + y2, AddSubgroup.mem_top _, ?_⟩
    show x - d q (y' + y2) ∈ (⊥ : AddSubgroup (C q))
    rw [AddSubgroup.mem_bot, map_add, hy2]; abel
  · intro x' _ hx'
    cases q with
    | zero =>
      refine ⟨x', AddSubgroup.mem_top _, trivial, 0, AddSubgroup.mem_top _, ?_⟩
      show x' - x' - d 0 0 ∈ K 0
      rw [sub_self, map_zero, sub_zero]; exact zero_mem _
    | succ m =>
      have hx'' : d m x' ∈ K m := hx'
      obtain ⟨w, hw, hdw⟩ := hcur m (Nat.le_succ m) _ hx'' (OMA.aux7 hC m x')
      refine ⟨x' - w, AddSubgroup.mem_top _, ?_, 0, AddSubgroup.mem_top _, ?_⟩
      · show d m (x' - w) ∈ (⊥ : AddSubgroup (C m))
        rw [AddSubgroup.mem_bot, map_sub, hdw, sub_self]
      · show x' - (x' - w) - d (m+1) 0 ∈ K (m+1)
        rw [map_zero, sub_zero, sub_sub_cancel]; exact hw

theorem OMA.aux14 (C : ℕ → Type) [∀ n, AddCommGroup (C n)] (d : ∀ n, C (n + 1) →+ C n)
    (C' : ℕ → Type) [∀ n, AddCommGroup (C' n)] (d' : ∀ n, C' (n + 1) →+ C' n)
    (f : ∀ n, C n →+ C' n)
    (K : ∀ n, AddSubgroup (C n)) (K' : ∀ n, AddSubgroup (C' n))
    (hC : ∀ n (x : C (n + 2)), d n (d (n + 1) x) = 0)
    (hC' : ∀ n (x : C' (n + 2)), d' n (d' (n + 1) x) = 0)
    (hf : ∀ n (x : C (n + 1)), f n (d n x) = d' n (f (n + 1) x))
    (hfK : ∀ n (x : C n), x ∈ K n → f n x ∈ K' n)
    (h : ∀ n, IsSubquotHIsoAt C d (fun _ => ⊤) K C' d' (fun _ => ⊤) K' f n) (q : ℕ)
    (hcur : ∀ q', q' ≤ q → IsSubAcyclicAt C d K q')
    (hcur' : ∀ q', q' ≤ q → IsSubAcyclicAt C' d' K' q') :
    IsSubquotHIsoAt C d (fun _ => ⊤) (fun _ => ⊥) C' d' (fun _ => ⊤) (fun _ => ⊥) f q := by
  unfold IsSubquotHIsoAt at h ⊢
  obtain ⟨hi, hs⟩ := h q
  constructor
  · intro x _ hx hyp
    obtain ⟨y', _, hy'⟩ := hyp
    have hy'' : f q x - d' q y' = 0 := AddSubgroup.mem_bot.1 hy'
    have hxc := OMA.aux11 hx
    obtain ⟨y, _, hy⟩ := hi x (AddSubgroup.mem_top _) (OMA.aux15 K hxc)
      ⟨y', AddSubgroup.mem_top _, by rw [hy'']; exact zero_mem _⟩
    have hc : IsCycleAt C d q (x - d q y) := OMA.aux16 hC y hxc
    obtain ⟨y2, _, hy2⟩ := hcur q le_rfl _ hy hc
    refine ⟨y + y2, AddSubgroup.mem_top _, ?_⟩
    show x - d q (y + y2) ∈ (⊥ : AddSubgroup (C q))
    rw [AddSubgroup.mem_bot, map_add, hy2]; abel
  · intro x' _ hx'
    have hx'c := OMA.aux11 hx'
    cases q with
    | zero =>
      obtain ⟨x, _, _, y', _, hz⟩ := hs x' (AddSubgroup.mem_top _) trivial
      obtain ⟨y2', _, hy2'⟩ := hcur' 0 le_rfl _ hz trivial
      refine ⟨x, AddSubgroup.mem_top _, trivial, y' + y2', AddSubgroup.mem_top _, ?_⟩
      show x' - f 0 x - d' 0 (y' + y2') ∈ (⊥ : AddSubgroup (C' 0))
      rw [AddSubgroup.mem_bot, map_add, hy2']; abel
    | succ m =>
      have hx'0 : d' m x' = 0 := hx'c
      obtain ⟨x, _, hx, y', _, hz⟩ := hs x' (AddSubgroup.mem_top _)
        (show d' m x' ∈ K' m by rw [hx'0]; exact zero_mem _)
      have hx1 : d m x ∈ K m := hx
      obtain ⟨w, hw, hdw⟩ := hcur m (Nat.le_succ m) _ hx1 (OMA.aux7 hC m x)
      have hz2 : x' - f (m+1) (x - w) - d' (m+1) y' ∈ K' (m+1) := by
        have e : x' - f (m+1) (x - w) - d' (m+1) y'
            = (x' - f (m+1) x - d' (m+1) y') + f (m+1) w := by
          simp only [map_sub]; abel
        rw [e]; exact (K' (m+1)).add_mem hz (hfK _ _ hw)
      have hz2c : IsCycleAt C' d' (m+1) (x' - f (m+1) (x - w) - d' (m+1) y') := by
        show d' m (x' - f (m+1) (x - w) - d' (m+1) y') = 0
        rw [map_sub, map_sub, hC', ← hf, map_sub (d m), hdw, sub_self, map_zero, hx'0]
        abel
      obtain ⟨y2', _, hy2'⟩ := hcur' (m+1) le_rfl _ hz2 hz2c
      refine ⟨x - w, AddSubgroup.mem_top _, ?_, y' + y2', AddSubgroup.mem_top _, ?_⟩
      · show d m (x - w) ∈ (⊥ : AddSubgroup (C m))
        rw [AddSubgroup.mem_bot, map_sub, hdw, sub_self]
      · show x' - f (m+1) (x - w) - d' (m+1) (y' + y2') ∈ (⊥ : AddSubgroup (C' (m+1)))
        rw [AddSubgroup.mem_bot, map_add, hy2']; abel

theorem OMA.solution : type_of% @OMA.S_mo_468605.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro A _ dh dv B _ dB ε c hdh hdv hcomm hε hex hac
    obtain ⟨hex1, hex2, hex3, hex4⟩ := hex
    exact ⟨fun n hn => OMA.aux9 A dh dv c hdh hcomm hac n hn,
      fun n hn => OMA.aux8 A dh dv B dB ε c hdh hdv hcomm hε hex1 hex2 hex3 hex4 hac n hn⟩
  · intro C _ d C' _ d' f γ γ' hC hC' hf h1 h1' hle hle' hsub hsub' hfγ hgr
    have h2a : ∀ r, 1 ≤ r → ∀ n,
        IsSubquotHIsoAt C d (fun _ => ⊤) (γ r) C' d' (fun _ => ⊤) (γ' r) f n := by
      intro r hr
      induction r, hr using Nat.le_induction with
      | base =>
        intro n
        unfold IsSubquotHIsoAt
        refine ⟨fun x _ _ _ => ⟨0, AddSubgroup.mem_top _, by rw [h1 n]; exact AddSubgroup.mem_top _⟩,
          fun x' _ _ => ⟨0, AddSubgroup.mem_top _, ?_, 0, AddSubgroup.mem_top _,
            by rw [h1' n]; exact AddSubgroup.mem_top _⟩⟩
        cases n with
        | zero => trivial
        | succ m =>
          show d m 0 ∈ γ 1 m
          rw [map_zero]; exact zero_mem _
      | succ r hr ih =>
        exact OMA.aux10 C d C' d' f (γ r) (γ (r+1)) (γ' r) (γ' (r+1)) hC hC' hf
          (hle r) (hle' r) (hfγ r) (hfγ (r+1)) (hgr r hr) ih
    refine ⟨h2a, fun hcur hcur' q => ?_⟩
    have hr : ∀ q', q' ≤ q → 2 ^ q' < 2 ^ q + 1 := fun q' hq' =>
      Nat.lt_succ_of_le (Nat.pow_le_pow_right (by norm_num) hq')
    exact OMA.aux14 C d C' d' f (γ (2^q+1)) (γ' (2^q+1)) hC hC' hf (hfγ _)
      (h2a _ (Nat.succ_le_succ (Nat.zero_le _))) q
      (fun q' hq' => hcur _ q' (hr q' hq')) (fun q' hq' => hcur' _ q' (hr q' hq'))
  · intro C _ d γ hC hsub hcur q r hr
    exact OMA.aux13 C d (γ r) hC q
      (fun q' hq' => hcur r q' (lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) hq') hr))
