-- Upstream: statements/mo-44627.lean (declaration OMA.S_mo_44627.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_44627
import Mathlib

open OMA.S_mo_44627

theorem OMA.aux1 : ∀ {m : ℕ} (f : Fin m → ℂ), finSum f = ∑ i, f i := by
  intro m
  induction m with
  | zero => intro f; simp [finSum]
  | succ m ih => intro f; rw [Fin.sum_univ_succ, finSum, ih]

theorem OMA.aux2 {q : ℕ} (r : Fin (q + 1)) (s : Fin q) : skipIdx r s = r.succAbove s := by
  unfold skipIdx
  by_cases h : s.1 < r.1
  · rw [if_pos h, Fin.succAbove_of_castSucc_lt _ _ (by simpa [Fin.lt_def] using h)]
    rfl
  · rw [if_neg h, Fin.succAbove_of_le_castSucc _ _ (by simpa [Fin.le_def] using not_lt.1 h)]
    rfl

theorem OMA.aux9 {m : ℕ} (a b i : Fin m) : swapFin a b i = Equiv.swap a b i := by
  simp [swapFin, Equiv.swap_apply_def]

noncomputable def OMA.aux3 (n : ℕ) (j : Fin n) : Fin n → ℂ := Pi.single j 1

noncomputable def OMA.aux4 {n : ℕ} (α : Fin n → ℂ) : (Fin n → ℂ) →ₗ[ℂ] ℂ :=
  ∑ j, α j • LinearMap.proj j

theorem OMA.aux5 {n : ℕ} (α : Fin n → ℂ) (j : Fin n) : OMA.aux4 α (OMA.aux3 n j) = α j := by
  simp [OMA.aux4, OMA.aux3, LinearMap.sum_apply, Pi.single_apply]

theorem OMA.aux6 {n q : ℕ} (ω : (Fin q → Fin n) → ℂ) (h : IsAlt n q ω) :
    ∃ A : (Fin n → ℂ) [⋀^Fin q]→ₗ[ℂ] ℂ, ∀ J, A (fun i => OMA.aux3 n (J i)) = ω J := by
  let m : MultilinearMap ℂ (fun _ : Fin q => Fin n → ℂ) ℂ :=
    ∑ J : Fin q → Fin n, ω J •
      (MultilinearMap.mkPiAlgebra ℂ (Fin q) ℂ).compLinearMap (fun i => LinearMap.proj (J i))
  have hm : ∀ v, m v = ∑ J : Fin q → Fin n, ω J * ∏ i, v i (J i) := by
    intro v
    simp [m, MultilinearMap.sum_apply]
  have halt : ∀ (v : Fin q → Fin n → ℂ) (a b : Fin q), v a = v b → a ≠ b → m v = 0 := by
    intro v a b hv hab
    rw [hm]
    have hinv : Function.Involutive (fun J : Fin q → Fin n => fun i => J (Equiv.swap a b i)) := by
      intro J; funext i; simp
    have hv' : ∀ i, v (Equiv.swap a b i) = v i := by
      intro i
      by_cases hia : i = a
      · subst hia; rw [Equiv.swap_apply_left]; exact hv.symm
      · by_cases hib : i = b
        · subst hib; rw [Equiv.swap_apply_right]; exact hv
        · rw [Equiv.swap_apply_of_ne_of_ne hia hib]
    have key : ∑ J : Fin q → Fin n, ω J * ∏ i, v i (J i) =
        - ∑ J : Fin q → Fin n, ω J * ∏ i, v i (J i) := by
      rw [← Finset.sum_neg_distrib]
      rw [← Equiv.sum_comp (Function.Involutive.toPerm _ hinv)
        (fun J => ω J * ∏ i, v i (J i))]
      refine Finset.sum_congr rfl (fun J _ => ?_)
      show ω (fun i => J (Equiv.swap a b i)) * ∏ i, v i (J (Equiv.swap a b i)) = _
      have e1 : ω (fun i => J (Equiv.swap a b i)) = - ω J := by
        have := h.2 J a b hab
        simp only [OMA.aux9] at this
        exact this
      have e2 : ∏ i, v i (J (Equiv.swap a b i)) = ∏ i, v i (J i) := by
        rw [← Equiv.prod_comp (Equiv.swap a b) (fun i => v i (J i))]
        refine Finset.prod_congr rfl (fun i _ => ?_)
        rw [hv' i]
      rw [e1, e2]; ring
    have h2 : (2 : ℂ) * ∑ J : Fin q → Fin n, ω J * ∏ i, v i (J i) = 0 := by
      linear_combination key
    simpa using h2
  refine ⟨⟨m, halt⟩, fun J => ?_⟩
  show m _ = _
  rw [hm, Finset.sum_eq_single J]
  · simp [OMA.aux3]
  · intro J' _ hne
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [OMA.aux3, Pi.single_apply, hi]),
      mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem OMA.aux7 {n q : ℕ} (A : (Fin n → ℂ) [⋀^Fin q]→ₗ[ℂ] ℂ) :
    IsAlt n q (fun J => A (fun i => OMA.aux3 n (J i))) := by
  constructor
  · intro J a b hab h
    exact A.map_eq_zero_of_eq _ (by show OMA.aux3 n (J a) = OMA.aux3 n (J b); rw [h]) hab
  · intro J a b hab
    have h := A.map_swap (fun i => OMA.aux3 n (J i)) hab
    show A (fun i => OMA.aux3 n (J (swapFin a b i))) = - A (fun i => OMA.aux3 n (J i))
    rw [← h]
    congr 1

theorem OMA.aux8 {n q : ℕ} (α : Fin n → ℂ) (A : (Fin n → ℂ) [⋀^Fin q]→ₗ[ℂ] ℂ)
    (J : Fin (q + 1) → Fin n) :
    AlternatingMap.alternatizeUncurryFin ((OMA.aux4 α).smulRight A)
      (fun i => OMA.aux3 n (J i)) =
      wedge01 α (fun J' => A (fun i => OMA.aux3 n (J' i))) J := by
  rw [AlternatingMap.alternatizeUncurryFin_apply]
  unfold wedge01
  rw [OMA.aux1]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  have e : r.removeNth (fun i => OMA.aux3 n (J i)) = fun s => OMA.aux3 n (J (skipIdx r s)) := by
    funext s
    rw [OMA.aux2]
    rfl
  rw [e]
  simp only [LinearMap.smulRight_apply, AlternatingMap.smul_apply, OMA.aux5, smul_eq_mul]
  rw [zsmul_eq_mul]
  push_cast
  ring

theorem OMA.aux10 {n q : ℕ} (α : Fin n → ℂ) (ω : (Fin q → Fin n) → ℂ) (h : IsAlt n q ω) :
    IsAlt n (q + 1) (wedge01 α ω) ∧ wedge01 α (wedge01 α ω) = fun _ => 0 := by
  obtain ⟨A, hA⟩ := OMA.aux6 ω h
  have hA' : (fun J' => A (fun i => OMA.aux3 n (J' i))) = ω := funext hA
  have e1 : wedge01 α ω = fun J => AlternatingMap.alternatizeUncurryFin
      ((OMA.aux4 α).smulRight A) (fun i => OMA.aux3 n (J i)) := by
    funext J
    rw [OMA.aux8, hA']
  refine ⟨?_, ?_⟩
  · rw [e1]
    exact OMA.aux7 _
  · funext J
    rw [e1, ← OMA.aux8]
    have hg : (OMA.aux4 α).smulRight (AlternatingMap.alternatizeUncurryFin
        ((OMA.aux4 α).smulRight A)) =
        AlternatingMap.alternatizeUncurryFinLM ∘ₗ
          ((OMA.aux4 α).smulRight ((OMA.aux4 α).smulRight A)) := by
      refine LinearMap.ext (fun x => ?_)
      simp only [LinearMap.smulRight_apply, LinearMap.comp_apply,
        AlternatingMap.alternatizeUncurryFinLM_apply, AlternatingMap.alternatizeUncurryFin_smul]
    rw [hg, AlternatingMap.alternatizeUncurryFin_alternatizeUncurryFinLM_comp_of_symmetric]
    · rfl
    · intro x y
      simp only [LinearMap.smulRight_apply, LinearMap.smul_apply]
      rw [smul_comm]

theorem OMA.aux11 {n q : ℕ} (j : Fin n) (J : Fin q → Fin n) (i : Fin q) :
    consIdx j J i.succ = J i := by
  cases i
  rfl

theorem OMA.aux12 {n q : ℕ} (j : Fin n) (J : Fin q → Fin n) :
    consIdx j J 0 = j := rfl

theorem OMA.aux13 {m : ℕ} (a b i : Fin m) :
    swapFin a.succ b.succ i.succ = (swapFin a b i).succ := by
  unfold swapFin
  simp only [Fin.succ_inj]
  split_ifs <;> rfl

theorem OMA.aux14 {m : ℕ} (a b : Fin m) : swapFin a.succ b.succ 0 = 0 := by
  unfold swapFin
  rw [if_neg (Fin.succ_ne_zero a).symm, if_neg (Fin.succ_ne_zero b).symm]

theorem OMA.aux15 {n q : ℕ} (v : Fin n → ℂ) (ω : (Fin (q + 1) → Fin n) → ℂ)
    (h : IsAlt n (q + 1) ω) : IsAlt n q (contract01 v ω) := by
  constructor
  · intro J a b hab hJ
    unfold contract01
    rw [OMA.aux1]
    refine Finset.sum_eq_zero (fun j _ => ?_)
    rw [h.1 (consIdx j J) a.succ b.succ (fun e => hab (Fin.succ_injective _ e))
      (by rw [OMA.aux11, OMA.aux11, hJ]), mul_zero]
  · intro J a b hab
    unfold contract01
    rw [OMA.aux1, OMA.aux1, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have e : consIdx j (fun i => J (swapFin a b i)) =
        fun i => consIdx j J (swapFin a.succ b.succ i) := by
      funext i
      refine Fin.cases ?_ (fun i' => ?_) i
      · rw [OMA.aux14]; rfl
      · rw [OMA.aux13, OMA.aux11, OMA.aux11]
    rw [e, h.2 (consIdx j J) a.succ b.succ (fun e => hab (Fin.succ_injective _ e))]
    ring

theorem OMA.aux16 {n q : ℕ} (j : Fin n) (J : Fin (q + 1) → Fin n) (r : Fin (q + 1)) :
    (fun s => consIdx j J (skipIdx r.succ s)) = consIdx j (fun s => J (skipIdx r s)) := by
  funext s
  refine Fin.cases ?_ (fun s' => ?_) s
  · rfl
  · rw [OMA.aux11]
    have e : skipIdx r.succ s'.succ = (skipIdx r s').succ := by
      unfold skipIdx
      by_cases h : s'.1 < r.1
      · have h' : (s'.succ).1 < (r.succ).1 := by simpa using h
        rw [if_pos h, if_pos h']; rfl
      · have h' : ¬ (s'.succ).1 < (r.succ).1 := by simpa using h
        rw [if_neg h, if_neg h']; rfl
    rw [e, OMA.aux11]

theorem OMA.aux17 {n q : ℕ} (j : Fin n) (J : Fin q → Fin n) :
    (fun s => consIdx j J (skipIdx 0 s)) = J := by
  funext s
  have e : skipIdx (0 : Fin (q + 1)) s = s.succ := by
    unfold skipIdx
    rw [if_neg (by simp)]
    rfl
  rw [e, OMA.aux11]

theorem OMA.aux18 {n q : ℕ} (α v : Fin n → ℂ) (ω : (Fin (q + 1) → Fin n) → ℂ)
    (J : Fin (q + 1) → Fin n) :
    wedge01 α (contract01 v ω) J + contract01 v (wedge01 α ω) J =
      finSum (fun j => α j * v j) * ω J := by
  have h1 : wedge01 α (contract01 v ω) J = ∑ r : Fin (q + 1), ∑ j : Fin n,
      (-1 : ℂ) ^ (r : ℕ) * α (J r) * (v j * ω (consIdx j (fun s => J (skipIdx r s)))) := by
    unfold wedge01 contract01
    rw [OMA.aux1]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [OMA.aux1, Finset.mul_sum]
  have h2 : contract01 v (wedge01 α ω) J = ∑ j : Fin n, (α j * v j * ω J -
      ∑ r : Fin (q + 1),
        (-1 : ℂ) ^ (r : ℕ) * α (J r) * (v j * ω (consIdx j (fun s => J (skipIdx r s))))) := by
    unfold contract01 wedge01
    rw [OMA.aux1]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [OMA.aux1, Fin.sum_univ_succ, OMA.aux17, OMA.aux12, mul_add, Finset.mul_sum]
    have e : ∀ r : Fin (q + 1), v j * ((-1 : ℂ) ^ ((r.succ : Fin (q + 2)) : ℕ) *
        α (consIdx j J r.succ) * ω (fun s => consIdx j J (skipIdx r.succ s))) =
        - ((-1 : ℂ) ^ (r : ℕ) * α (J r) * (v j * ω (consIdx j (fun s => J (skipIdx r s))))) := by
      intro r
      rw [OMA.aux16, OMA.aux11, Fin.val_succ, pow_succ]
      ring
    rw [Finset.sum_congr rfl (fun r _ => e r), Finset.sum_neg_distrib]
    simp only [Fin.val_zero, pow_zero, one_mul]
    ring
  rw [h1, h2, OMA.aux1, Finset.sum_sub_distrib, Finset.sum_comm, Finset.sum_mul]
  ring

theorem OMA.aux19 {n q : ℕ} (ω : (Fin q → Fin n) → ℂ) :
    wedge01 (fun _ : Fin n => (0 : ℂ)) ω = fun _ => 0 := by
  funext J
  unfold wedge01
  rw [OMA.aux1]
  simp

theorem OMA.aux20 {n q : ℕ} (α : Fin n → ℂ) (c : ℂ) (ω : (Fin q → Fin n) → ℂ) :
    wedge01 α (fun J => c * ω J) = fun J => c * wedge01 α ω J := by
  funext J
  unfold wedge01
  rw [OMA.aux1, OMA.aux1, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun r _ => by ring)

theorem OMA.aux26 {n p q : ℕ} {ω : (Fin p → Fin n) → (Fin q → Fin n) → ℂ}
    (h : IsBidegreeAlt n p q ω) :
    (∀ (I : Fin p → Fin n) (J : Fin q → Fin n) (a b : Fin p), a ≠ b → I a = I b → ω I J = 0) ∧
    (∀ (I : Fin p → Fin n) (J : Fin q → Fin n) (a b : Fin p), a ≠ b →
      ω (fun i => I (swapFin a b i)) J = - ω I J) ∧
    (∀ (I : Fin p → Fin n) (J : Fin q → Fin n) (a b : Fin q), a ≠ b → J a = J b → ω I J = 0) ∧
    (∀ (I : Fin p → Fin n) (J : Fin q → Fin n) (a b : Fin q), a ≠ b →
      ω I (fun i => J (swapFin a b i)) = - ω I J) :=
  ⟨fun I J a b hab e => (h.1 J).1 I a b hab e, fun I J a b hab => (h.1 J).2 I a b hab,
    fun I J a b hab e => (h.2 I).1 J a b hab e, fun I J a b hab => (h.2 I).2 J a b hab⟩

theorem OMA.aux21 {n p q : ℕ} (α : Fin n → ℂ) (ω : (Fin p → Fin n) → (Fin q → Fin n) → ℂ)
    (h : IsBidegreeAlt n p q ω) : IsBidegreeAlt n p (q + 1) (wedgeForm α ω) := by
  refine ⟨fun J => ⟨?_, ?_⟩, fun I => (OMA.aux10 α (ω I) (h.2 I)).1⟩
  · intro I a b hab hI
    show wedge01 α (ω I) J = 0
    unfold wedge01
    rw [OMA.aux1]
    refine Finset.sum_eq_zero (fun r _ => ?_)
    rw [(OMA.aux26 h).1 I _ a b hab hI, mul_zero]
  · intro I a b hab
    show wedge01 α (ω (fun i => I (swapFin a b i))) J = - wedge01 α (ω I) J
    unfold wedge01
    rw [OMA.aux1, OMA.aux1, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [(OMA.aux26 h).2.1 I _ a b hab]
    ring

theorem OMA.aux22 {n p q : ℕ} (v : Fin n → ℂ)
    (ω : (Fin p → Fin n) → (Fin (q + 1) → Fin n) → ℂ)
    (h : IsBidegreeAlt n p (q + 1) ω) : IsBidegreeAlt n p q (contractForm v ω) := by
  refine ⟨fun J => ⟨?_, ?_⟩, fun I => OMA.aux15 v (ω I) (h.2 I)⟩
  · intro I a b hab hI
    show contract01 v (ω I) J = 0
    unfold contract01
    rw [OMA.aux1]
    refine Finset.sum_eq_zero (fun r _ => ?_)
    rw [(OMA.aux26 h).1 I _ a b hab hI, mul_zero]
  · intro I a b hab
    show contract01 v (ω (fun i => I (swapFin a b i))) J = - contract01 v (ω I) J
    unfold contract01
    rw [OMA.aux1, OMA.aux1, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [(OMA.aux26 h).2.1 I _ a b hab]
    ring

theorem OMA.aux23 {n p q : ℕ} (c : ℂ) (ω : (Fin p → Fin n) → (Fin q → Fin n) → ℂ)
    (h : IsBidegreeAlt n p q ω) : IsBidegreeAlt n p q (fun I J => c * ω I J) := by
  refine ⟨fun J => ⟨?_, ?_⟩, fun I => ⟨?_, ?_⟩⟩
  · intro I a b hab hI
    show c * ω I J = 0
    rw [(OMA.aux26 h).1 I J a b hab hI, mul_zero]
  · intro I a b hab
    show c * ω (fun i => I (swapFin a b i)) J = - (c * ω I J)
    rw [(OMA.aux26 h).2.1 I J a b hab]
    ring
  · intro J a b hab hJ
    show c * ω I J = 0
    rw [(OMA.aux26 h).2.2.1 I J a b hab hJ, mul_zero]
  · intro J a b hab
    show c * ω I (fun i => J (swapFin a b i)) = - (c * ω I J)
    rw [(OMA.aux26 h).2.2.2 I J a b hab]
    ring

theorem OMA.aux24 {n : ℕ} (α : Fin n → ℂ) (ω : (Fin 0 → Fin n) → ℂ) (J : Fin 1 → Fin n) :
    wedge01 α ω J = α (J 0) * ω (fun s => J (skipIdx 0 s)) := by
  unfold wedge01
  rw [OMA.aux1]
  simp

theorem OMA.aux25 (Γ : Type) [DecidableEq Γ] (z₀ : Γ) (n p : ℕ) (lam : Γ → Fin n → ℂ)
    (hl : IsNondegSpectrum Γ z₀ n lam) :
    (∀ (ω : Γ → (Fin p → Fin n) → (Fin 0 → Fin n) → ℂ),
        dbar lam ω = (fun _ _ _ => 0) → ω = avgForm z₀ ω) ∧
      (∀ (q : ℕ) (ω : Γ → (Fin p → Fin n) → (Fin (q + 1) → Fin n) → ℂ),
        IsPeriodicForm Γ n p (q + 1) ω →
        dbar lam ω = (fun _ _ _ => 0) →
        ∃ η : Γ → (Fin p → Fin n) → (Fin q → Fin n) → ℂ,
          IsPeriodicForm Γ n p q η ∧ dbar lam η = subForm ω (avgForm z₀ ω)) := by
  constructor
  · intro ω hd
    funext k I J
    show ω k I J = if k = z₀ then ω z₀ I J else 0
    by_cases hk : k = z₀
    · rw [if_pos hk, hk]
    · rw [if_neg hk]
      obtain ⟨j, hj⟩ := hl.2 k hk
      have h1 : wedge01 (lam k) (ω k I) (fun _ => j) = 0 :=
        congrFun (congrFun (congrFun hd k) I) (fun _ => j)
      rw [OMA.aux24] at h1
      have h2 : (fun s : Fin 0 => (fun _ : Fin 1 => j) (skipIdx 0 s)) = J :=
        funext (fun s => Fin.elim0 s)
      rw [h2] at h1
      rcases mul_eq_zero.1 h1 with h3 | h3
      · exact absurd h3 hj
      · exact h3
  · intro q ω hω hd
    have hu : ∀ k, ∃ u : Fin n → ℂ, k ≠ z₀ → finSum (fun j => lam k j * u j) = 1 := by
      intro k
      by_cases hk : k = z₀
      · exact ⟨fun _ => 0, fun h => absurd hk h⟩
      · obtain ⟨j, hj⟩ := hl.2 k hk
        refine ⟨Pi.single j (lam k j)⁻¹, fun _ => ?_⟩
        rw [OMA.aux1]
        simp [Pi.single_apply, hj]
    choose u hu using hu
    refine ⟨fun k => contractForm (u k) (ω k), fun k => OMA.aux22 (u k) (ω k) (hω k), ?_⟩
    funext k I J
    show wedge01 (lam k) (contract01 (u k) (ω k I)) J =
      ω k I J - (if k = z₀ then ω z₀ I J else 0)
    by_cases hk : k = z₀
    · rw [if_pos hk, hk, hl.1, OMA.aux19]
      simp
    · rw [if_neg hk, sub_zero]
      have h1 := OMA.aux18 (lam k) (u k) (ω k I) J
      have h2 : wedge01 (lam k) (ω k I) = fun _ => 0 := by
        funext J'
        exact congrFun (congrFun (congrFun hd k) I) J'
      rw [h2, hu k hk, one_mul] at h1
      rw [← h1]
      unfold contract01
      rw [OMA.aux1]
      simp

theorem OMA.solution : type_of% @OMA.S_mo_44627.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n p q α ω h
    refine ⟨OMA.aux21 α ω h, ?_⟩
    funext I
    exact (OMA.aux10 α (ω I) (h.2 I)).2
  · intro n p α v ω I J
    show contract01 v (wedge01 α (ω I)) J = _
    unfold contract01
    rw [OMA.aux1, OMA.aux1, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [OMA.aux24, OMA.aux12]
    have h2 : (fun s : Fin 0 => consIdx j J (skipIdx 0 s)) = J :=
      funext (fun s => Fin.elim0 s)
    rw [h2]
    ring
  · intro n p q α v ω h
    exact ⟨OMA.aux22 v ω h, fun I J => OMA.aux18 α v (ω I) J⟩
  · intro Γ _ z₀ n p lam hl
    obtain ⟨h1, h2⟩ := OMA.aux25 Γ z₀ n p lam hl
    exact ⟨fun ω _ hd => h1 ω hd, h2⟩
  · intro Γ _ z₀ n p lam phase hl hph
    obtain ⟨h1, h2⟩ := OMA.aux25 Γ z₀ n p lam hl
    constructor
    · intro ω _ hd
      have h := h1 ω hd
      funext k I J
      show phase k * ω k I J - ω k I J = 0
      by_cases hk : k = z₀
      · rw [hk, hph]; ring
      · have h3 : ω k I J = if k = z₀ then ω z₀ I J else 0 :=
          congrFun (congrFun (congrFun h k) I) J
        rw [if_neg hk] at h3
        rw [h3]; ring
    · intro q ω hω hd
      obtain ⟨η, hη, hdη⟩ := h2 q ω hω hd
      refine ⟨fun k I J => (phase k - 1) * η k I J,
        fun k => OMA.aux23 (phase k - 1) (η k) (hη k), ?_⟩
      funext k I J
      show wedge01 (lam k) (fun J => (phase k - 1) * η k I J) J = phase k * ω k I J - ω k I J
      rw [OMA.aux20]
      have h3 : wedge01 (lam k) (η k I) J = ω k I J - (if k = z₀ then ω z₀ I J else 0) :=
        congrFun (congrFun (congrFun hdη k) I) J
      show (phase k - 1) * wedge01 (lam k) (η k I) J = _
      rw [h3]
      by_cases hk : k = z₀
      · rw [hk, hph]; ring
      · rw [if_neg hk]; ring
  · intro Γ _ z₀ n p q lam hl
    constructor
    · intro c₁ c₂ η h
      funext I J
      have h3 : wedge01 (lam z₀) (η z₀ I) J =
          (if z₀ = z₀ then c₁ I J else 0) - (if z₀ = z₀ then c₂ I J else 0) :=
        congrFun (congrFun (congrFun h z₀) I) J
      rw [hl.1, OMA.aux19, if_pos rfl, if_pos rfl] at h3
      exact (sub_eq_zero.1 h3.symm)
    · constructor
      · funext j
        simp [stdSpectrum]
      · intro k hk
        by_contra hc
        apply hk
        have h0 : ∀ j, k.1 j = 0 ∧ k.2 j = 0 := by
          intro j
          have h1 : stdSpectrum n k j = 0 := by
            by_contra h2
            exact hc ⟨j, h2⟩
          unfold stdSpectrum at h1
          have hre := congrArg Complex.re h1
          have him := congrArg Complex.im h1
          simp at hre him
          exact ⟨by exact_mod_cast him, by exact_mod_cast hre⟩
        exact Prod.ext (funext fun j => (h0 j).1) (funext fun j => (h0 j).2)
