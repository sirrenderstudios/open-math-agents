-- Upstream: statements/mo-64509.lean (declaration OMA.S_mo_64509.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_64509
import Mathlib

open OMA.S_mo_64509
open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_64509.main := by
  intro C _ _
  have hZre : ∀ x : ClassPair, (Z x).re = -(x.2 : ℝ) := fun x => rfl
  have hZim : ∀ x : ClassPair, (Z x).im = (x.1 : ℝ) := fun x => rfl
  have harg : ∀ x : ClassPair, 0 < x.1 →
      (Z x).arg = Real.pi / 2 + Real.arctan (S_mo_64509.slope x) := by
    intro x hx
    have ha : (0 : ℝ) < x.1 := by exact_mod_cast hx
    have hs : 0 < Real.sqrt (1 + S_mo_64509.slope x ^ 2) := Real.sqrt_pos.2 (by positivity)
    have key : Z x = ((x.1 * Real.sqrt (1 + S_mo_64509.slope x ^ 2) : ℝ) : ℂ) *
        (Complex.cos ((Real.pi / 2 + Real.arctan (S_mo_64509.slope x) : ℝ) : ℂ) +
          Complex.sin ((Real.pi / 2 + Real.arctan (S_mo_64509.slope x) : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_add, Real.sin_add,
        Real.cos_pi_div_two, Real.sin_pi_div_two, Real.sin_arctan, Real.cos_arctan]
      apply Complex.ext
      · simp only [hZre, Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.mul_im, Complex.add_im, Complex.I_re, Complex.I_im]
        simp only [S_mo_64509.slope]
        field_simp
        ring
      · simp only [hZim, Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.mul_im, Complex.add_im, Complex.I_re, Complex.I_im]
        field_simp
        ring
    rw [key, Complex.arg_mul_cos_add_sin_mul_I (by positivity)]
    constructor
    · linarith [Real.neg_pi_div_two_lt_arctan (S_mo_64509.slope x), Real.pi_pos]
    · linarith [Real.arctan_lt_pi_div_two (S_mo_64509.slope x), Real.pi_pos]
  have hcmp : ∀ x y : ClassPair, 0 < x.1 → 0 < y.1 →
      ((S_mo_64509.slope x < S_mo_64509.slope y ↔ (Z x).arg < (Z y).arg) ∧
       (S_mo_64509.slope x ≤ S_mo_64509.slope y ↔ (Z x).arg ≤ (Z y).arg)) := by
    intro x y hx hy
    rw [harg x hx, harg y hy]
    exact ⟨by rw [add_lt_add_iff_left]; exact Real.arctan_strictMono.lt_iff_lt.symm,
      by rw [add_le_add_iff_left]; exact Real.arctan_strictMono.le_iff_le.symm⟩
  have slt : ∀ x y : ClassPair, 0 < x.1 → x.1 = y.1 → x.2 < y.2 → S_mo_64509.slope x < S_mo_64509.slope y := by
    intro x y hx he hd
    unfold S_mo_64509.slope
    rw [← he, div_lt_div_iff_of_pos_right (by exact_mod_cast hx)]
    exact_mod_cast hd
  have sle : ∀ x y : ClassPair, 0 < x.1 → x.1 = y.1 → x.2 ≤ y.2 → S_mo_64509.slope x ≤ S_mo_64509.slope y := by
    intro x y hx he hd
    unfold S_mo_64509.slope
    rw [← he]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hd) (by exact_mod_cast hx.le)
  refine ⟨?_, ?_, harg, hcmp, ?_⟩
  · rintro ⟨L, hL⟩
    have h1 := hL (1, 1) (by norm_num)
    have h2 := hL (2, 2) (by norm_num)
    have e : ((2 : ℤ), (2 : ℤ)) = (1, 1) + (1, 1) := rfl
    rw [e, map_add, h1] at h2
    simp [S_mo_64509.slope] at h2
  · intro x
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · have := Complex.abs_im_le_norm (Z x)
      rw [hZim] at this
      simpa [Real.norm_eq_abs] using this
    · have := Complex.abs_re_le_norm (Z x)
      rw [hZre, abs_neg] at this
      simpa [Real.norm_eq_abs] using this
  · intro cl
    constructor
    · rintro ⟨X, hX, h0⟩ ⟨L, hL⟩
      have := hL X hX
      rw [h0, map_zero] at this
      simp [upper] at this
    · intro hz hpos hadd
      have hz' : ∀ X, IsZero X → (cl X).1 = 0 ∧ (cl X).2 = 0 := by
        intro X hX
        rw [hz X hX]
        exact ⟨rfl, rfl⟩
      have hrk0 : ∀ X, 0 ≤ (cl X).1 := by
        intro X
        by_cases hX : IsZero X
        · rw [(hz' X hX).1]
        · rcases hpos X hX with h | ⟨h, _⟩ <;> omega
      have hdeg0 : ∀ X, (cl X).1 = 0 → 0 ≤ (cl X).2 := by
        intro X h0
        by_cases hX : IsZero X
        · rw [(hz' X hX).2]
        · rcases hpos X hX with h | ⟨_, h⟩ <;> omega
      have hcok : ∀ {F E : C} (i : F ⟶ E), Mono i → ¬ IsIso i → ¬ IsZero (cokernel i) := by
        intro F E i hi hni hQ
        have := Preadditive.epi_of_isZero_cokernel i hQ
        exact hni (isIso_of_mono_of_epi i)
      have hpos' : ∀ X, 0 < (cl X).1 → ¬ IsZero X := by
        intro X h hX
        rw [(hz' X hX).1] at h
        exact lt_irrefl _ h
      refine ⟨?_, ?_, ?_⟩
      · intro X hX
        rcases hpos X hX with h | ⟨h1, h2⟩
        · left
          rw [hZim]
          exact_mod_cast h
        · right
          rw [hZim, hZre]
          have : (0 : ℝ) < (cl X).2 := by exact_mod_cast h2
          exact ⟨by exact_mod_cast h1, by linarith⟩
      · intro F E i hi
        rw [hadd i hi, map_add]
      · intro E hE htf
        have key : ∀ (F : C) (i : F ⟶ E), Mono i → ¬ IsIso i → ¬ IsZero F →
            0 < (cl F).1 ∧ ((cl F).1 < (cl E).1 ∨ S_mo_64509.slope (cl F) < S_mo_64509.slope (cl E)) := by
          intro F i hi hni hF
          have hFp := htf F i hi hF
          refine ⟨hFp, ?_⟩
          have he := hadd i hi
          have a1 := congrArg Prod.fst he
          have a2 := congrArg Prod.snd he
          simp only [Prod.fst_add, Prod.snd_add] at a1 a2
          rcases hpos _ (hcok i hi hni) with h | ⟨h1, h2⟩
          · left
            omega
          · right
            exact slt _ _ hFp (by omega) (by omega)
        have gen : ∀ R : ℝ → ℝ → Prop, (∀ a b c, a ≤ b → R b c → R a c) →
            (∀ a b, a < b → R a b) →
            (∀ x y : ClassPair, 0 < x.1 → 0 < y.1 →
              (R (S_mo_64509.slope x) (S_mo_64509.slope y) ↔ R (Z x).arg (Z y).arg)) →
            (slopeTest cl E R ↔ phaseTest cl E R) ∧
            ((∀ {A B : C}, (A ≅ B) → cl A = cl B) →
              (∀ Q : C, ∃ (B : C) (q : Q ⟶ B), Epi q ∧ (cl (kernel q)).1 = 0 ∧
                torsionFree cl B) →
              (bundleTest cl E R ↔ phaseTest cl E R)) := by
          intro R hRle hRlt hRZ
          constructor
          · constructor
            · intro hS F i hi hni hF
              obtain ⟨hFp, h | h⟩ := key F i hi hni hF
              · exact (hRZ _ _ hFp hE).1 (hS F i hi hni hFp h)
              · exact (hRZ _ _ hFp hE).1 (hRlt _ _ h)
            · intro hP F i hi hni hFp _
              exact (hRZ _ _ hFp hE).2 (hP F i hi hni (hpos' F hFp))
          · intro hisoinv hdec
            have hepi : ∀ {X Y : C} (p : X ⟶ Y), Epi p → cl X = cl (kernel p) + cl Y := by
              intro X Y p hp
              rw [hadd (kernel.ι p) inferInstance]
              congr 1
              exact hisoinv (IsColimit.coconePointUniqueUpToIso
                (cokernelIsCokernel (kernel.ι p))
                (Abelian.epiIsCokernelOfKernel (KernelFork.ofι (kernel.ι p) (kernel.condition p))
                  (kernelIsKernel p)))
            constructor
            · intro hB F i hi hni hF
              have hFp := htf F i hi hF
              obtain ⟨B, q, hq, hkq, htfB⟩ := hdec (cokernel i)
              have hpe : Epi (cokernel.π i ≫ q) := epi_comp _ _
              have e1 := hadd i hi
              have e2 := hepi q hq
              have e3 := hepi _ hpe
              have hkqd := hdeg0 _ hkq
              have a1 := congrArg Prod.fst e1
              have a2 := congrArg Prod.snd e1
              have b1 := congrArg Prod.fst e2
              have b2 := congrArg Prod.snd e2
              have c1 := congrArg Prod.fst e3
              have c2 := congrArg Prod.snd e3
              simp only [Prod.fst_add, Prod.snd_add] at a1 a2 b1 b2 c1 c2
              rcases (hrk0 B).lt_or_eq with hBp | hB0
              · have hs := hB B _ hpe htfB (by omega) (by omega)
                have hle : S_mo_64509.slope (cl F) ≤ S_mo_64509.slope (cl (kernel (cokernel.π i ≫ q))) :=
                  sle _ _ hFp (by omega) (by omega)
                exact (hRZ _ _ hFp hE).1 (hRle _ _ _ hle hs)
              · have hBz : IsZero B := by
                  by_contra h
                  have := htfB B (𝟙 B) inferInstance h
                  omega
                have hb := hz' B hBz
                rcases hpos _ (hcok i hi hni) with h | ⟨h1, h2⟩
                · omega
                · exact (hRZ _ _ hFp hE).1 (hRlt _ _ (slt _ _ hFp (by omega) (by omega)))
            · intro hP B p hp htfB hk1 hk2
              have hni : ¬ IsIso (kernel.ι p) := by
                intro hI
                have := hisoinv (asIso (kernel.ι p))
                rw [this] at hk2
                exact lt_irrefl _ hk2
              exact (hRZ _ _ hk1 hE).2 (hP _ (kernel.ι p) inferInstance hni (hpos' _ hk1))
        have g1 := gen (· < ·) (fun a b c h1 h2 => lt_of_le_of_lt h1 h2) (fun a b h => h)
          (fun x y hx hy => (hcmp x y hx hy).1)
        have g2 := gen (· ≤ ·) (fun a b c h1 h2 => le_trans h1 h2) (fun a b h => h.le)
          (fun x y hx hy => (hcmp x y hx hy).2)
        exact ⟨g1.1, g2.1, fun hi hd => ⟨g1.2 hi hd, g2.2 hi hd⟩⟩
