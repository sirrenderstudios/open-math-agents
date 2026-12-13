-- Upstream: statements/mo-397612.lean (declaration OMA.S_mo_397612.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_397612
import Mathlib

open OMA.S_mo_397612
open scoped TensorProduct

theorem OMA.aux1 {O : ℕ → Type*} {a b : ℕ} (h : a = b) (e : ∀ n, O n) :
    castArity h (e a) = e b := by
  subst h; rfl

theorem OMA.aux2 {O : ℕ → Type*} {a b : ℕ} (h : a = b) (h' : b = a) (x : O b) :
    castArity h (castArity h' x) = x := by
  subst h; rfl

theorem OMA.aux3 {O : ℕ → Type*} {a b : ℕ} (h : a = b) (x y : O a)
    (hxy : castArity h x = castArity h y) : x = y := by
  subst h; exact hxy

theorem OMA.aux4 {k : Type*} [Field k] {V W : Type*} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (Φ : V ⊗[k] W ≃ₗ[k] k) : Module.finrank k V = 1 := by
  have h := Φ.finrank_eq
  rw [Module.finrank_tensorProduct, Module.finrank_self] at h
  exact Nat.dvd_one.1 ⟨_, h.symm⟩

theorem OMA.aux5 {k : Type*} [Field k] {V W : Type*} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (Φ : V ⊗[k] W ≃ₗ[k] k) (x : V) (hx : x ≠ 0) :
    ∃ x' : W, Φ (x ⊗ₜ[k] x') ≠ 0 := by
  by_contra hne
  simp only [not_exists, not_not] at hne
  have h1 := (finrank_eq_one_iff_of_nonzero' x hx).1 (OMA.aux4 Φ)
  have h2 : ∀ t : V ⊗[k] W, Φ t = 0 := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul v w =>
      obtain ⟨c, rfl⟩ := h1 v
      rw [← TensorProduct.smul_tmul', map_smul, hne, smul_zero]
    | add a b ha hb => rw [map_add, ha, hb, add_zero]
  have h3 := h2 (Φ.symm 1)
  simp at h3

def OMA.aux7 {k : Type} [Field k] {O : ℕ → Type} [∀ n, AddCommGroup (O n)]
    [∀ n, Module k (O n)]
    (circ : ∀ m n, Fin (m + 1) → O (m + 1) →ₗ[k] O n →ₗ[k] O (m + n))
    (e0 : O 0) (u : O 1) (e2 : O 2) : ∀ n, O n
  | 0 => e0
  | 1 => u
  | (n+2) => castArity (Nat.add_comm 1 (n+1)) (circ 1 (n+1) 0 e2 (OMA.aux7 circ e0 u e2 (n+1)))

theorem OMA.aux8 (m : ℕ) : insertPerm m 2 0 (Equiv.swap 0 1) =
    Equiv.swap (⟨0, by omega⟩ : Fin (m+2)) ⟨1, by omega⟩ := by
  ext ⟨j, hj⟩
  rcases j with _ | _ | j
  · simp [insertPerm]
  · simp [insertPerm]
  · rw [Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])]
    simp [insertPerm]

theorem OMA.aux6 (k : Type) [Field k] (O : ℕ → Type)
    [∀ n, AddCommGroup (O n)] [∀ n, Module k (O n)]
    (actO : ∀ n, Equiv.Perm (Fin n) → O n ≃ₗ[k] O n)
    (uO : O 1)
    (circO : ∀ m n, Fin (m + 1) → O (m + 1) →ₗ[k] O n →ₗ[k] O (m + n))
    (hop : IsSymmetricOperad O actO uO circO)
    (hinv : IsHadamardInvertible O actO uO circO) :
    (∀ n σ, actO n σ = LinearEquiv.refl k (O n)) ∧
      ∃ φ : ∀ n, O n ≃ₗ[k] k,
        φ 1 uO = 1 ∧
        (∀ n σ x, φ n (actO n σ x) = φ n x) ∧
        (∀ m n i x y, φ (m + n) (circO m n i x y) = φ (m + 1) x * φ n y) := by
  obtain ⟨A1, A2, A3, A4, A5, A6, A7⟩ := hop
  obtain ⟨P, iP1, iP2, actP, uP, circP, Φ, hΦ1, hΦ2, hΦ3⟩ := hinv
  have hfr : ∀ n, Module.finrank k (O n) = 1 := fun n => OMA.aux4 (Φ n)
  have hsp : ∀ n (v : O n), v ≠ 0 → ∀ w, ∃ c : k, c • v = w :=
    fun n v hv => (finrank_eq_one_iff_of_nonzero' v hv).1 (hfr n)
  have hnd : ∀ m n i (x : O (m+1)) (y : O n), x ≠ 0 → y ≠ 0 → circO m n i x y ≠ 0 := by
    intro m n i x y hx hy h0
    obtain ⟨x', hx'⟩ := OMA.aux5 (Φ (m+1)) x hx
    obtain ⟨y', hy'⟩ := OMA.aux5 (Φ n) y hy
    have h := hΦ3 m n i x y x' y'
    rw [h0, TensorProduct.zero_tmul, map_zero] at h
    exact mul_ne_zero hx' hy' h.symm
  have hinj : ∀ m n i (x x' : O (m+1)) (y : O n), y ≠ 0 →
      circO m n i x y = circO m n i x' y → x = x' := by
    intro m n i x x' y hy h
    by_contra hne
    apply hnd m n i (x - x') y (sub_ne_zero.2 hne) hy
    rw [map_sub, LinearMap.sub_apply, h, sub_self]
  have hex : ∀ n, ∃ v : O n, v ≠ 0 := by
    intro n
    have : Nontrivial (O n) :=
      Module.nontrivial_of_finrank_pos (R := k) (by rw [hfr n]; exact one_pos)
    exact exists_ne 0
  have hu : uO ≠ 0 := by
    intro h
    rw [h, TensorProduct.zero_tmul, map_zero] at hΦ1
    exact zero_ne_one hΦ1
  have hsw : ∀ x : O 2, actO 2 (Equiv.swap 0 1) x = x := by
    intro x
    obtain ⟨y, hy⟩ := hex 0
    have h7 := A7 0 0 x y y
    have hsb : swapBlock 0 0 = 1 := Equiv.ext fun j => (Nat.not_lt_zero _ j.2).elim
    rw [hsb, A1] at h7
    have h7' : binaryComp circO 0 0 (actO 2 (Equiv.swap 0 1) x) y y
        = binaryComp circO 0 0 x y y := h7
    unfold binaryComp at h7'
    have h8 := hinj 0 0 _ _ _ y hy h7'
    have h9 := OMA.aux3 _ _ _ h8
    exact hinj 1 0 _ _ _ y hy h9
  have hsw2 : ∀ m (w : O (m+2)),
      actO (m+2) (Equiv.swap (⟨0, by omega⟩ : Fin (m+2)) ⟨1, by omega⟩) w = w := by
    intro m w
    obtain ⟨x, hx⟩ := hex (m+1)
    obtain ⟨y, hy⟩ := hex 2
    obtain ⟨c, rfl⟩ := hsp (m+2) (circO m 2 0 x y) (hnd m 2 0 x y hx hy) w
    rw [map_smul, ← OMA.aux8 m, A6, hsw]
  have hact : ∀ n σ, actO n σ = LinearEquiv.refl k (O n) := by
    intro n σ
    rcases n with _ | _ | m
    · rw [Subsingleton.elim σ 1, A1]
    · have hσ : σ = 1 := Equiv.ext fun j => Fin.ext (by
        have h1 := j.2
        have h2 := (σ j).2
        simp only [Equiv.Perm.coe_one, id_eq]
        omega)
      rw [hσ, A1]
    · refine Equiv.Perm.swap_induction_on σ (A1 _) ?_
      intro f x y hxy ih
      ext w
      rw [A2, ih]
      simp only [LinearEquiv.refl_apply]
      have h01 : (⟨0, by omega⟩ : Fin (m+2)) ≠ ⟨1, by omega⟩ := by
        intro h; exact absurd (congrArg Fin.val h) (by simp)
      obtain ⟨g, hg⟩ := isConj_iff.1 (Equiv.Perm.isConj_swap h01 hxy)
      rw [← hg, A2, A2, hsw2, ← A2, mul_inv_cancel, A1]
      rfl
  obtain ⟨e2, he2⟩ := hex 2
  obtain ⟨y0, hy0⟩ := hex 0
  obtain ⟨c, hc⟩ := hsp 1 (circO 1 0 0 e2 y0) (hnd 1 0 0 e2 y0 he2 hy0) uO
  have he0c : circO 1 0 0 e2 (c • y0) = uO := by rw [map_smul]; exact hc
  have he0 : c • y0 ≠ 0 := by
    intro h
    rw [h, map_zero] at he0c
    exact hu he0c.symm
  set e : ∀ n, O n := OMA.aux7 circO (c • y0) uO e2 with hedef
  have hes : ∀ n, e (n+2) = castArity (Nat.add_comm 1 (n+1)) (circO 1 (n+1) 0 e2 (e (n+1))) :=
    fun n => rfl
  have G1 : ∀ n, circO 1 n 0 e2 (e n) = e (1+n) := by
    intro n
    rcases n with _ | n
    · exact he0c
    · calc circO 1 (n+1) 0 e2 (e (n+1))
          = castArity (Nat.add_comm 1 (n+1)).symm (castArity (Nat.add_comm 1 (n+1))
              (circO 1 (n+1) 0 e2 (e (n+1)))) := (OMA.aux2 _ _ _).symm
        _ = castArity (Nat.add_comm 1 (n+1)).symm (e (n+2)) := by rw [hes n]
        _ = e (1+(n+1)) := OMA.aux1 (O := O) _ e
  have G1' : ∀ n, circO 1 n ⟨1, Nat.lt_succ_self 1⟩ e2 (e n) = e (1+n) := by
    intro n
    have h7 := A7 1 n e2 uO (e n)
    rw [hact, hact] at h7
    simp only [LinearEquiv.refl_apply] at h7
    unfold binaryComp at h7
    rw [A4, A4, G1 n, OMA.aux2] at h7
    exact h7
  have G1all : ∀ n (i : Fin 2), circO 1 n i e2 (e n) = e (1+n) := by
    intro n i
    rcases i with ⟨_ | _ | i, hi⟩
    · exact G1 n
    · exact G1' n
    · omega
  have G : ∀ m p (i : Fin (m+1)), circO m p i (e (m+1)) (e p) = e (m+p) := by
    intro m
    induction m with
    | zero =>
      intro p i
      obtain ⟨i, hi⟩ := i
      have hi0 : i = 0 := by omega
      subst hi0
      have h3 := A3 p (e p)
      rw [OMA.aux1 (O := O) _ e] at h3
      exact h3
    | succ m ih =>
      intro p i
      have key : ∀ (i : Fin 2) (j : Fin (m+1)) (i' : Fin (1+m+1)), i'.1 = i.1 + j.1 →
          circO (1+m) p i' (e (1+m+1)) (e p) = e (1+m+p) := by
        intro i j i' hij
        have h5 := A5 1 m p i j e2 (e (m+1)) (e p)
        rw [G1all (m+1) i, ih p j, G1all (m+p) i, OMA.aux1 (O := O) _ e] at h5
        have hi' : i' = ⟨i.1 + j.1, by omega⟩ := Fin.ext hij
        rw [hi']
        exact h5
      have hQ : ∀ (i' : Fin (1+m+1)), circO (1+m) p i' (e (1+m+1)) (e p) = e (1+m+p) := by
        intro i'
        by_cases h0 : i'.1 = 0
        · exact key ⟨0, by omega⟩ ⟨0, by omega⟩ i' (by show i'.1 = 0 + 0; omega)
        · exact key ⟨1, by omega⟩ ⟨i'.1 - 1, by omega⟩ i' (by show i'.1 = 1 + (i'.1 - 1); omega)
      have hT : ∀ M (hM : M = m+1),
          (∀ i' : Fin (M+1), circO M p i' (e (M+1)) (e p) = e (M+p)) →
          ∀ i' : Fin (m+1+1), circO (m+1) p i' (e (m+1+1)) (e p) = e (m+1+p) := by
        intro M hM h; subst hM; exact h
      exact hT (1+m) (Nat.add_comm 1 m) hQ i
  have hne : ∀ n, e n ≠ 0 := by
    intro n
    induction n with
    | zero => exact he0
    | succ n ih =>
      intro h
      apply ih
      have h1 := G n 0 0
      rw [h, map_zero, LinearMap.zero_apply] at h1
      exact h1.symm
  let ψ : ∀ n, k ≃ₗ[k] O n := fun n =>
    LinearEquiv.ofBijective (LinearMap.toSpanSingleton k (O n) (e n))
      ⟨fun a b h => smul_left_injective k (hne n) h, fun w => hsp n (e n) (hne n) w⟩
  have hψ : ∀ n a, ψ n a = a • e n := fun _ _ => rfl
  refine ⟨hact, fun n => (ψ n).symm, ?_, ?_, ?_⟩
  · rw [LinearEquiv.symm_apply_eq, hψ, one_smul]; rfl
  · intro n σ x; rw [hact]; rfl
  · intro m n i x y
    obtain ⟨a, rfl⟩ := (ψ (m+1)).surjective x
    obtain ⟨b, rfl⟩ := (ψ n).surjective y
    rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_eq,
      hψ, hψ, hψ, map_smul, map_smul, LinearMap.smul_apply, G, smul_smul, mul_comm]

theorem OMA.solution : type_of% @OMA.S_mo_397612.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro k _ O _ _ actO uO circO hop hinv
    exact OMA.aux6 k O actO uO circO hop hinv
  · intro k _ d₁ d₂ n σ τ
    have hsq : (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : k) * (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : k) = 1 := by
      rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]; simp
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold suspDeg; ring
    · unfold suspDeg; ring
    · unfold suspSign; split <;> simp
    · unfold suspSign; split <;> simp
    · by_cases h1 : Even d₁ <;> by_cases h2 : Even d₂ <;>
        simp [suspSign, h1, h2, Int.even_add, hsq]
    · by_cases h1 : Even d₁ <;> simp [suspSign, h1, hsq]
  · intro X μ₁ μ₂ e₁ e₂ h1 h2 h3
    have he : e₁ = e₂ := by
      have h := h3 e₁ e₂ e₂ e₁
      rw [(h2 e₁).2, (h2 e₁).1, (h1 e₂).1, (h1 e₂).2, (h1 e₁).1, (h2 e₂).1] at h
      exact h
    subst he
    have hμ : ∀ a b, μ₁ a b = μ₂ a b := by
      intro a b
      have h := h3 a e₁ e₁ b
      rw [(h2 a).2, (h2 b).1, (h1 a).2, (h1 b).1] at h
      exact h
    refine ⟨rfl, funext fun a => funext fun b => hμ a b, ?_, ?_⟩
    · intro a b
      have h := h3 e₁ a b e₁
      rw [(h2 a).1, (h2 b).2, (h1 b).1, (h1 a).2] at h
      rw [h, hμ]
    · intro a b c
      have h := h3 a b e₁ c
      rw [(h2 c).1, (h1 a).2, ← hμ a b, ← hμ a (μ₁ b c)] at h
      exact h
