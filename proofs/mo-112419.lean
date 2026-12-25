import OMAStatements.S_mo_112419

private lemma part1 (x : ℝ) (hx : |x| < 1) :
    ∑' n : ℕ+, (Nat.totient n : ℝ) * x ^ (n : ℕ) / (1 - x ^ (n : ℕ)) = x / (1 - x) ^ 2 := by
  have hnorm : ‖x‖ < 1 := by simpa [Real.norm_eq_abs] using hx
  have hgeom_sum : ∀ n : ℕ+, HasSum (fun k : ℕ+ => x ^ ((n : ℕ) * (k : ℕ))) (x ^ (n : ℕ) / (1 - x ^ (n : ℕ))) := by
    intro n
    have hxn : ‖x ^ (n : ℕ)‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg x) hnorm n.pos.ne'
    have h0 := hasSum_geometric_of_norm_lt_one hxn
    have h1 := h0.mul_left (x ^ (n : ℕ))
    have heq : (fun k : ℕ => x ^ (n : ℕ) * (x ^ (n : ℕ)) ^ k) = (fun k : ℕ => x ^ ((n : ℕ) * (k + 1))) := by
      ext k; rw [← pow_mul, ← pow_add, mul_add, mul_one, add_comm]
    rw [heq, ← div_eq_mul_inv] at h1
    have hbij : Function.Bijective (fun k : ℕ => (⟨k + 1, Nat.succ_pos k⟩ : ℕ+)) := by
      refine ⟨fun a b h => by simpa using h, fun k => ⟨k.1 - 1, Subtype.ext (by change k.1 - 1 + 1 = k.1; have := k.2; omega)⟩⟩
    exact (Equiv.ofBijective _ hbij).hasSum_iff.mp h1
  have hprod_summable : Summable (fun p : ℕ+ × ℕ+ => (Nat.totient p.1 : ℝ) * x ^ ((p.1 : ℕ) * (p.2 : ℕ))) := by
    have habs : Summable (fun p : ℕ+ × ℕ+ => ‖(Nat.totient p.1 : ℝ) * x ^ ((p.1 : ℕ) * (p.2 : ℕ))‖) := by
      have hdom : ∀ p : ℕ+ × ℕ+,
          ‖(Nat.totient p.1 : ℝ) * x ^ ((p.1 : ℕ) * (p.2 : ℕ))‖ ≤
          ((p.1 : ℕ) : ℝ) * |x| ^ ((p.1 : ℕ) * (p.2 : ℕ)) := by
        intro p
        rw [norm_mul, Real.norm_natCast, norm_pow, Real.norm_eq_abs]
        gcongr
        exact_mod_cast Nat.totient_le p.1
      -- Actually, simpler: fiberwise over m = p.1 * p.2!
      -- Even simpler: compare with (p.1 * |x|^p.1) * |x|^(p.2 - 1)? Wait: p.1 * p.2 >= p.1 + p.2 - 1!
      have hle : ∀ p : ℕ+ × ℕ+,
          ‖(Nat.totient p.1 : ℝ) * x ^ ((p.1 : ℕ) * (p.2 : ℕ))‖ ≤
          ((p.1 : ℕ) : ℝ) * |x| ^ (p.1 : ℕ) * |x| ^ ((p.2 : ℕ) - 1) := by
        intro p
        refine (hdom p).trans ?_
        rw [mul_assoc, ← pow_add]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hp1 : 1 ≤ (p.1 : ℕ) := p.1.pos
        have hp2 : 1 ≤ (p.2 : ℕ) := p.2.pos
        have hineq : (p.1 : ℕ) + ((p.2 : ℕ) - 1) ≤ (p.1 : ℕ) * (p.2 : ℕ) := by
          have : (p.1 : ℕ) * 1 + ((p.2 : ℕ) - 1) ≤ (p.1 : ℕ) * (p.2 : ℕ) := by
            have h1' : 1 * ((p.2 : ℕ) - 1) ≤ (p.1 : ℕ) * ((p.2 : ℕ) - 1) := Nat.mul_le_mul_right _ hp1
            have h2' : (p.1 : ℕ) * (p.2 : ℕ) = (p.1 : ℕ) * 1 + (p.1 : ℕ) * ((p.2 : ℕ) - 1) := by
              rw [← mul_add]; congr 1; omega
            omega
          simpa using this
        exact pow_le_pow_of_le_one (abs_nonneg x) hx.le hineq
      have hs1 : Summable (fun n : ℕ+ => ((n : ℕ) : ℝ) * |x| ^ (n : ℕ)) := by
        have h := (hasSum_coe_mul_geometric_of_norm_lt_one (show ‖|x|‖ < 1 by simpa [Real.norm_eq_abs] using hx)).summable
        exact h.comp_injective Subtype.val_injective
      have hs2 : Summable (fun k : ℕ+ => |x| ^ ((k : ℕ) - 1)) := by
        have h := summable_geometric_of_abs_lt_one (show |(|x|)| < 1 by simpa using hx)
        exact h.comp_injective (fun a b hab => by
          apply Subtype.ext
          have ha : 0 < a.1 := a.2
          have hb : 0 < b.1 := b.2
          have hsub : a.1 - 1 = b.1 - 1 := hab
          omega)
      exact (hs1.mul_of_nonneg hs2 (fun _ => by positivity) (fun _ => by positivity)).of_nonneg_of_le
        (fun _ => norm_nonneg _) hle
    exact habs.of_norm
  have hlhs : ∑' n : ℕ+, (Nat.totient n : ℝ) * x ^ (n : ℕ) / (1 - x ^ (n : ℕ)) =
      ∑' p : ℕ+ × ℕ+, (Nat.totient p.1 : ℝ) * x ^ ((p.1 : ℕ) * (p.2 : ℕ)) := by
    rw [hprod_summable.tsum_prod]
    congr 1
    ext n
    rw [mul_div_assoc, ← (hgeom_sum n).tsum_eq, ← tsum_mul_left]
  rw [hlhs]
  -- Group by fiber m = p.1 * p.2
  have hfiber : ∑' p : ℕ+ × ℕ+, (Nat.totient p.1 : ℝ) * x ^ ((p.1 : ℕ) * (p.2 : ℕ)) =
      ∑' m : ℕ+, ((m : ℕ) : ℝ) * x ^ (m : ℕ) := by
    let eSig : (Σ m : ℕ+, {p : ℕ+ × ℕ+ // p.1 * p.2 = m}) ≃ ℕ+ × ℕ+ := Equiv.sigmaFiberEquiv (fun p : ℕ+ × ℕ+ => p.1 * p.2)
    let F : (Σ m : ℕ+, {p : ℕ+ × ℕ+ // p.1 * p.2 = m}) → ℝ :=
      fun c => (Nat.totient (eSig c).1 : ℝ) * x ^ (((eSig c).1 : ℕ) * ((eSig c).2 : ℕ))
    have hF : Summable F := hprod_summable.comp_injective eSig.injective
    have hEq1 : ∑' p : ℕ+ × ℕ+, (Nat.totient p.1 : ℝ) * x ^ ((p.1 : ℕ) * (p.2 : ℕ)) = ∑' c, F c :=
      (eSig.tsum_eq (fun p : ℕ+ × ℕ+ => (Nat.totient p.1 : ℝ) * x ^ ((p.1 : ℕ) * (p.2 : ℕ)))).symm
    rw [hEq1]
    have hSig := hF.tsum_sigma' (by
      intro m
      have : Finite {p : ℕ+ × ℕ+ // p.1 * p.2 = m} := by
        refine Finite.of_injective (fun p : {p : ℕ+ × ℕ+ // p.1 * p.2 = m} => (⟨p.1.1, Nat.mem_divisors.mpr ⟨⟨p.1.2, (congrArg PNat.val p.2).symm⟩, m.pos.ne'⟩⟩ : {d : ℕ // d ∈ (m : ℕ).divisors})) ?_
        rintro ⟨⟨a1, b1⟩, h1⟩ ⟨⟨a2, b2⟩, h2⟩ heq
        have ha : a1 = a2 := Subtype.ext (congrArg (fun z : {d : ℕ // d ∈ (m : ℕ).divisors} => z.1) heq)
        subst ha
        have hb : b1 = b2 := mul_left_cancel (h1.trans h2.symm)
        subst hb
        rfl
      exact Summable.of_finite)
    rw [hSig]
    simp only [F, eSig, Equiv.sigmaFiberEquiv_apply]
    congr 1
    ext m
    have hfin : (fun p : {p : ℕ+ × ℕ+ // p.1 * p.2 = m} => (Nat.totient p.1.1 : ℝ) * x ^ ((p.1.1 : ℕ) * (p.1.2 : ℕ))) =
        (fun p : {p : ℕ+ × ℕ+ // p.1 * p.2 = m} => (Nat.totient p.1.1 : ℝ) * x ^ (m : ℕ)) := by
      ext ⟨⟨a, b⟩, hab⟩
      have hm : (a : ℕ) * (b : ℕ) = (m : ℕ) := congrArg PNat.val hab
      rw [hm]
    rw [hfin]
    let e : {p : ℕ+ × ℕ+ // p.1 * p.2 = m} ≃ {d : ℕ // d ∈ (m : ℕ).divisors} :=
      { toFun := fun p => ⟨p.1.1, Nat.mem_divisors.mpr ⟨⟨p.1.2, (congrArg PNat.val p.2).symm⟩, m.pos.ne'⟩⟩
        invFun := fun d =>
          have hdpos : 0 < d.1 := Nat.pos_of_mem_divisors d.2
          have hdvd : d.1 ∣ (m : ℕ) := Nat.dvd_of_mem_divisors d.2
          have hqpos : 0 < (m : ℕ) / d.1 := Nat.div_pos (Nat.le_of_dvd m.pos hdvd) hdpos
          ⟨(⟨d.1, hdpos⟩, ⟨(m : ℕ) / d.1, hqpos⟩), Subtype.ext (Nat.mul_div_cancel' hdvd)⟩
        left_inv := fun ⟨⟨a, b⟩, hab⟩ => by
          ext
          · rfl
          · have hm : (a : ℕ) * (b : ℕ) = (m : ℕ) := congrArg PNat.val hab
            apply Subtype.ext
            change (m : ℕ) / (a : ℕ) = (b : ℕ)
            rw [← hm, Nat.mul_div_cancel_left _ a.pos]
        right_inv := fun ⟨d, hd⟩ => by ext; rfl }
    have he := e.tsum_eq (fun d : {d : ℕ // d ∈ (m : ℕ).divisors} => (Nat.totient d.1 : ℝ) * x ^ (m : ℕ))
    dsimp only [e, Equiv.coe_fn_mk] at he
    rw [he]
    rw [tsum_fintype, Finset.univ_eq_attach, ← Finset.sum_mul, Finset.sum_attach (m : ℕ).divisors (fun d => (Nat.totient d : ℝ))]
    have htot : ∑ d ∈ (m : ℕ).divisors, (Nat.totient d : ℝ) = ((m : ℕ) : ℝ) := by
      exact_mod_cast Nat.sum_totient (m : ℕ)
    rw [htot]
  rw [hfiber]
  -- Now ∑' m : ℕ+, m * x^m = ∑' m : ℕ, m * x^m = x / (1 - x)^2
  have hnat : ∑' m : ℕ+, ((m : ℕ) : ℝ) * x ^ (m : ℕ) = ∑' m : ℕ, (m : ℝ) * x ^ m := by
    have h0 : ∑' m : ℕ, (m : ℝ) * x ^ m = ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * x ^ (m + 1) := by
      rw [(hasSum_coe_mul_geometric_of_norm_lt_one hnorm).summable.tsum_eq_zero_add]
      simp
    rw [h0]
    let e : ℕ+ ≃ ℕ :=
      { toFun := fun n => (n : ℕ) - 1
        invFun := fun n => ⟨n + 1, Nat.succ_pos n⟩
        left_inv := fun n => Subtype.ext (by change (n : ℕ) - 1 + 1 = (n : ℕ); have := n.pos; omega)
        right_inv := fun n => by simp }
    rw [← e.tsum_eq (fun m : ℕ => ((m + 1 : ℕ) : ℝ) * x ^ (m + 1))]
    congr 1; ext n
    have hn : (n : ℕ) - 1 + 1 = (n : ℕ) := by have := n.pos; omega
    change ((n : ℕ) : ℝ) * x ^ (n : ℕ) = ((((n : ℕ) - 1 + 1 : ℕ) : ℝ)) * x ^ ((n : ℕ) - 1 + 1)
    rw [hn]
  rw [hnat]
  exact tsum_coe_mul_geometric_of_norm_lt_one hnorm

theorem OMA.solution : type_of% @OMA.S_mo_112419.main := by
  refine ⟨part1, ?_⟩
  have h := part1 (1 / 2) (by norm_num)
  have heq : (fun n : ℕ+ => (Nat.totient n : ℝ) / (2 ^ (n : ℕ) - 1)) =
      (fun n : ℕ+ => (Nat.totient n : ℝ) * (1 / 2 : ℝ) ^ (n : ℕ) / (1 - (1 / 2 : ℝ) ^ (n : ℕ))) := by
    ext n
    have h2 : (2 : ℝ) ^ (n : ℕ) ≠ 0 := by positivity
    have h2gt : (1 : ℝ) < (2 : ℝ) ^ (n : ℕ) := one_lt_pow₀ (by norm_num) n.pos.ne'
    have hden1 : (2 : ℝ) ^ (n : ℕ) - 1 ≠ 0 := by linarith
    have hden2 : 1 - (1 / 2 : ℝ) ^ (n : ℕ) ≠ 0 := by
      rw [one_div, inv_pow]
      have : ((2 : ℝ) ^ (n : ℕ))⁻¹ < 1 := inv_lt_one_of_one_lt₀ h2gt
      linarith
    rw [one_div, inv_pow]
    field_simp
  rw [heq, h]
  norm_num
