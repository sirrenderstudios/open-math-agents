import OMAStatements.S_mo_327692

open PowerSeries OMA.S_mo_327692

private def cnt (N : ℕ) (g : DihedralGroup 3) : ℕ :=
  (Finset.univ.filter fun w : Fin N → Fin 2 => (List.ofFn fun i => gen (w i)).prod = g).card

private lemma gen_mul_self (i : Fin 2) : gen i * gen i = 1 := by
  fin_cases i <;> decide

private lemma cnt_succ (N : ℕ) (g : DihedralGroup 3) :
    cnt (N + 1) g = cnt N (gen 0 * g) + cnt N (gen 1 * g) := by
  unfold cnt
  let f : (Fin (N + 1) → Fin 2) → Fin 2 × (Fin N → Fin 2) :=
    fun w => (w 0, fun i => w i.succ)
  have hf_bij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · intro w1 w2 h
      funext i
      refine Fin.cases ?_ ?_ i
      · exact congrArg Prod.fst h
      · intro j; exact congrFun (congrArg Prod.snd h) j
    · rintro ⟨a, v⟩
      refine ⟨Fin.cons a v, ?_⟩
      ext <;> simp [f]
  let e : (Fin (N + 1) → Fin 2) ≃ Fin 2 × (Fin N → Fin 2) := Equiv.ofBijective f hf_bij
  have hcard : (Finset.univ.filter fun w : Fin (N + 1) → Fin 2 =>
      (List.ofFn fun i => gen (w i)).prod = g).card =
      (Finset.univ.filter fun p : Fin 2 × (Fin N → Fin 2) =>
        gen p.1 * (List.ofFn fun i => gen (p.2 i)).prod = g).card := by
    refine Finset.card_bij (fun w _ => e w) ?_ ?_ ?_
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      have hof : (List.ofFn fun i => gen (w i)).prod =
          gen (w 0) * (List.ofFn fun i : Fin N => gen (w i.succ)).prod := by
        rw [List.ofFn_succ, List.prod_cons]
      simpa [e, f] using hof.symm.trans hw
    · intro w1 _ w2 _ h; exact e.injective h
    · intro p hp
      refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      have hof : (List.ofFn fun i => gen (e.symm p i)).prod =
          gen ((e.symm p) 0) * (List.ofFn fun i : Fin N => gen ((e.symm p) i.succ)).prod := by
        rw [List.ofFn_succ, List.prod_cons]
      have h0 : (e.symm p) 0 = p.1 := congrArg Prod.fst (e.apply_symm_apply p)
      have hs : ∀ i, (e.symm p) i.succ = p.2 i := fun i => congrFun (congrArg Prod.snd (e.apply_symm_apply p)) i
      rw [hof, h0]
      simp_rw [hs]
      exact hp
  rw [hcard]
  have hsplit : (Finset.univ.filter fun p : Fin 2 × (Fin N → Fin 2) =>
      gen p.1 * (List.ofFn fun i => gen (p.2 i)).prod = g) =
      (Finset.univ.filter fun v : Fin N → Fin 2 => (List.ofFn fun i => gen (v i)).prod = gen 0 * g).image (fun v => ((0 : Fin 2), v)) ∪
      (Finset.univ.filter fun v : Fin N → Fin 2 => (List.ofFn fun i => gen (v i)).prod = gen 1 * g).image (fun v => ((1 : Fin 2), v)) := by
    ext ⟨a, v⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image]
    fin_cases a
    · change (gen 0 * (List.ofFn fun i => gen (v i)).prod = g) ↔ _
      constructor
      · intro h
        left
        refine ⟨v, ?_, rfl⟩
        have := congrArg (gen 0 * ·) h
        simpa [← mul_assoc, gen_mul_self 0] using this
      · rintro (⟨v', hv', h⟩ | ⟨v', _, h⟩)
        · cases h
          rw [hv', ← mul_assoc, gen_mul_self 0, one_mul]
        · have hfst := congrArg Prod.fst h; simp at hfst
    · change (gen 1 * (List.ofFn fun i => gen (v i)).prod = g) ↔ _
      constructor
      · intro h
        right
        refine ⟨v, ?_, rfl⟩
        have := congrArg (gen 1 * ·) h
        simpa [← mul_assoc, gen_mul_self 1] using this
      · rintro (⟨v', _, h⟩ | ⟨v', hv', h⟩)
        · have hfst := congrArg Prod.fst h; simp at hfst
        · cases h
          rw [hv', ← mul_assoc, gen_mul_self 1, one_mul]
  rw [hsplit, Finset.card_union_of_disjoint]
  · rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
        Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
  · rw [Finset.disjoint_left]
    intro x hx hy
    simp only [Finset.mem_image] at hx hy
    rcases hx with ⟨_, _, rfl⟩
    rcases hy with ⟨_, _, h⟩
    have hfst := congrArg Prod.fst h; simp at hfst

private lemma cnt_two_step (N : ℕ) (g : DihedralGroup 3) :
    cnt (N + 2) g = 2 * cnt N g + cnt N (gen 0 * gen 1 * g) + cnt N (gen 1 * gen 0 * g) := by
  rw [cnt_succ, cnt_succ, cnt_succ]
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc]
  rw [gen_mul_self 0, gen_mul_self 1, one_mul]
  ring

private lemma cnt_sum_r (N : ℕ) :
    cnt (2 * N) (DihedralGroup.r 0) + cnt (2 * N) (DihedralGroup.r 1) + cnt (2 * N) (DihedralGroup.r 2) = 4 ^ N := by
  have hsr : ∀ (k : ℕ) (i : ZMod 3), cnt (2 * k) (DihedralGroup.sr i) = 0 := by
    intro k
    induction k with
    | zero =>
      intro i
      unfold cnt
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro w _
      simp only [List.ofFn_zero, List.prod_nil]
      intro h
      have : (1 : DihedralGroup 3) = DihedralGroup.r 0 := rfl
      rw [this] at h
      cases h
    | succ k ih =>
      intro i
      have h2 : 2 * (k + 1) = 2 * k + 2 := by ring
      rw [h2, cnt_two_step]
      have h01 : gen 0 * gen 1 * DihedralGroup.sr i = DihedralGroup.sr (i + 2) := by
        fin_cases i <;> decide
      have h10 : gen 1 * gen 0 * DihedralGroup.sr i = DihedralGroup.sr (i + 1) := by
        fin_cases i <;> decide
      rw [h01, h10, ih i, ih (i + 2), ih (i + 1)]
  have htot : ∑ g : DihedralGroup 3, cnt (2 * N) g = 2 ^ (2 * N) := by
    unfold cnt
    rw [← Finset.card_eq_sum_card_fiberwise (f := fun w : Fin (2 * N) → Fin 2 => (List.ofFn fun i => gen (w i)).prod)
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    simp [Fintype.card_fun]
  have huniv : (Finset.univ : Finset (DihedralGroup 3)) =
      {DihedralGroup.r 0, DihedralGroup.r 1, DihedralGroup.r 2,
       DihedralGroup.sr 0, DihedralGroup.sr 1, DihedralGroup.sr 2} := by decide
  rw [huniv] at htot
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at htot
  rw [hsr N 0, hsr N 1, hsr N 2] at htot
  have h4 : (4 : ℕ) ^ N = 2 ^ (2 * N) := by rw [pow_mul]; norm_num
  omega

private lemma cnt_odd_one (N : ℕ) : cnt (2 * N + 1) 1 = 0 := by
  have h1 : (1 : DihedralGroup 3) = DihedralGroup.r 0 := rfl
  rw [h1]
  have hsr : ∀ (k : ℕ) (i : ZMod 3), cnt (2 * k + 1) (DihedralGroup.r i) = 0 := by
    intro k
    induction k with
    | zero =>
      intro i
      rw [show 2 * 0 + 1 = 1 from rfl, cnt_succ]
      have h0 : gen 0 * DihedralGroup.r i = DihedralGroup.sr i := by fin_cases i <;> decide
      have h1' : gen 1 * DihedralGroup.r i = DihedralGroup.sr (1 + i) := by fin_cases i <;> decide
      rw [h0, h1']
      have hz : ∀ j : ZMod 3, cnt 0 (DihedralGroup.sr j) = 0 := by
        intro j; unfold cnt; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro w _; simp only [List.ofFn_zero, List.prod_nil]
        intro h; change DihedralGroup.r 0 = DihedralGroup.sr j at h; cases h
      rw [hz, hz]
    | succ k ih =>
      have h2 : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by ring
      intro i
      rw [h2, cnt_two_step]
      have h01 : gen 0 * gen 1 * DihedralGroup.r i = DihedralGroup.r (i + 1) := by fin_cases i <;> decide
      have h10 : gen 1 * gen 0 * DihedralGroup.r i = DihedralGroup.r (i + 2) := by fin_cases i <;> decide
      rw [h01, h10, ih i, ih (i + 1), ih (i + 2)]
  exact hsr N 0

private lemma cnt_even_one (N : ℕ) : 3 * cnt (2 * N) 1 = 2 + 4 ^ N := by
  have h1 : (1 : DihedralGroup 3) = DihedralGroup.r 0 := rfl
  rw [h1]
  induction N with
  | zero =>
    unfold cnt
    have : (Finset.univ.filter fun w : Fin 0 → Fin 2 => (List.ofFn fun i => gen (w i)).prod = DihedralGroup.r 0).card = 1 := by
      rw [Finset.filter_true_of_mem]
      · simp
      · intro w _; rfl
    rw [this]; norm_num
  | succ k ih =>
    have h2 : 2 * (k + 1) = 2 * k + 2 := by ring
    rw [h2, cnt_two_step]
    have h01 : gen 0 * gen 1 * DihedralGroup.r 0 = DihedralGroup.r 1 := by decide
    have h10 : gen 1 * gen 0 * DihedralGroup.r 0 = DihedralGroup.r 2 := by decide
    rw [h01, h10]
    have hsum := cnt_sum_r k
    have hpow : 4 ^ (k + 1) = 4 * 4 ^ k := by ring
    omega

private lemma inv_one_sub_c_X_sq (c : ℚ) :
    (1 - PowerSeries.C c * (PowerSeries.X : PowerSeries ℚ) ^ 2)⁻¹ =
      PowerSeries.mk (fun N : ℕ => if Even N then c ^ (N / 2) else 0) := by
  let f : PowerSeries ℚ := PowerSeries.mk (fun N : ℕ => if Even N then c ^ (N / 2) else 0)
  have hmul : (1 - PowerSeries.C c * (PowerSeries.X : PowerSeries ℚ) ^ 2) * f = 1 := by
    rw [sub_mul, one_mul, mul_assoc]
    ext n
    rw [map_sub, PowerSeries.coeff_one, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
    cases n with
    | zero =>
      simp [f]
    | succ m =>
      cases m with
      | zero =>
        simp [f]
      | succ k =>
        simp only [Nat.succ_eq_add_one, add_assoc, Nat.reduceAdd,
          le_add_iff_nonneg_left, zero_le, ↓reduceIte, add_tsub_cancel_right,
          PowerSeries.coeff_mk, f]
        have hev : Even (k + 2) ↔ Even k := by
          constructor
          · rintro ⟨r, hr⟩; exact ⟨r - 1, by omega⟩
          · rintro ⟨r, hr⟩; exact ⟨r + 1, by omega⟩
        by_cases hk : Even k
        · have hk2 : Even (k + 2) := hev.mpr hk
          simp only [hk, hk2, ↓reduceIte]
          have hdiv : (k + 2) / 2 = k / 2 + 1 := by omega
          rw [hdiv, pow_succ', sub_self]
          simp
        · have hk2 : ¬ Even (k + 2) := fun h => hk (hev.mp h)
          simp [hk, hk2]
  change (1 - PowerSeries.C c * (PowerSeries.X : PowerSeries ℚ) ^ 2)⁻¹ = f
  have hinv : (1 - PowerSeries.C c * (PowerSeries.X : PowerSeries ℚ) ^ 2)⁻¹ *
      (1 - PowerSeries.C c * (PowerSeries.X : PowerSeries ℚ) ^ 2) = 1 :=
    PowerSeries.inv_mul_cancel _ (by simp)
  calc (1 - PowerSeries.C c * (PowerSeries.X : PowerSeries ℚ) ^ 2)⁻¹
      _ = (1 - PowerSeries.C c * (PowerSeries.X : PowerSeries ℚ) ^ 2)⁻¹ * 1 := (mul_one _).symm
      _ = (1 - PowerSeries.C c * (PowerSeries.X : PowerSeries ℚ) ^ 2)⁻¹ *
            ((1 - PowerSeries.C c * (PowerSeries.X : PowerSeries ℚ) ^ 2) * f) := by rw [hmul]
      _ = ((1 - PowerSeries.C c * (PowerSeries.X : PowerSeries ℚ) ^ 2)⁻¹ *
            (1 - PowerSeries.C c * (PowerSeries.X : PowerSeries ℚ) ^ 2)) * f := (mul_assoc _ _ _).symm
      _ = 1 * f := by rw [hinv]
      _ = f := one_mul f

theorem OMA.solution : type_of% @OMA.S_mo_327692.main := by
  have h1 : (1 - (PowerSeries.X : PowerSeries ℚ) ^ 2)⁻¹ =
      PowerSeries.mk (fun N : ℕ => if Even N then (1 : ℚ) ^ (N / 2) else 0) := by
    simpa using inv_one_sub_c_X_sq 1
  have h4 : (1 - 4 * (PowerSeries.X : PowerSeries ℚ) ^ 2)⁻¹ =
      PowerSeries.mk (fun N : ℕ => if Even N then (4 : ℚ) ^ (N / 2) else 0) := by
    simpa [show (4 : PowerSeries ℚ) = PowerSeries.C 4 from rfl] using inv_one_sub_c_X_sq 4
  rw [h1, h4]
  ext N
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_C_mul, map_add,
      show (2 : PowerSeries ℚ) = PowerSeries.C 2 from rfl, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  change (cnt N 1 : ℚ) = _
  rcases Nat.even_or_odd N with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hev : Even (k + k) := ⟨k, rfl⟩
    simp only [hev, ↓reduceIte, one_pow, mul_one]
    have hdiv : (k + k) / 2 = k := by omega
    rw [hdiv, show k + k = 2 * k by omega]
    have hc := cnt_even_one k
    have hcQ : (3 : ℚ) * (cnt (2 * k) 1 : ℚ) = 2 + 4 ^ k := by exact_mod_cast hc
    linarith
  · have hodd : ¬ Even (2 * k + 1) := by
      rintro ⟨r, hr⟩; omega
    simp only [hodd, ↓reduceIte, mul_zero, add_zero]
    rw [cnt_odd_one k]
    norm_num
