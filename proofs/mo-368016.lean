-- Upstream: statements/mo-368016.lean (declaration OMA.S_mo_368016.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_368016
import Mathlib

namespace OMA.S_mo_368016

section
variable {E V : Type*} [Field E] [AddCommGroup V] [Module E V]

theorem sb_norm_right (s : V →ₗ[E] V) (n : ℕ) : normOp s n * (s - 1) = s ^ n - 1 := by
  induction n with
  | zero => simp [normOp]
  | succ n ih => rw [normOp, add_mul, ih, pow_succ]; noncomm_ring

theorem sb_norm_left (s : V →ₗ[E] V) (n : ℕ) : (s - 1) * normOp s n = s ^ n - 1 := by
  induction n with
  | zero => simp [normOp]
  | succ n ih => rw [normOp, mul_add, ih, pow_succ']; noncomm_ring

theorem sb_R (s : V →ₗ[E] V) (n : ℕ) :
    (s - 1) * (∑ j ∈ Finset.range n, normOp s j) = normOp s n - (n : V →ₗ[E] V) := by
  induction n with
  | zero => simp [normOp]
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, sb_norm_left, normOp]
    push_cast; abel

theorem sb_fix (s : V →ₗ[E] V) (v : V) (hv : v ∈ LinearMap.ker (s - 1)) (n : ℕ) :
    (s ^ n) v = v := by
  have h : s v = v := by
    have := LinearMap.mem_ker.mp hv
    simpa [sub_eq_zero] using this
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, Module.End.mul_apply, h, ih]

theorem sb_norm_fix (s : V →ₗ[E] V) (v : V) (hv : v ∈ LinearMap.ker (s - 1)) (n : ℕ) :
    (normOp s n) v = (n : E) • v := by
  induction n with
  | zero => simp [normOp]
  | succ n ih => rw [normOp, LinearMap.add_apply, ih, sb_fix s v hv]; push_cast; rw [add_smul, one_smul]

theorem sb_decomp (s : V →ₗ[E] V) (m : ℕ) (hm : (m : E) ≠ 0) (v : V) :
    v = ((m : E)⁻¹ • (normOp s m) v) +
      (s - 1) (-((m : E)⁻¹ • (∑ j ∈ Finset.range m, normOp s j) v)) := by
  have h := congrArg (fun T : V →ₗ[E] V => T v) (sb_R s m)
  simp only [Module.End.mul_apply] at h
  rw [map_neg, map_smul, h, LinearMap.sub_apply, Module.End.natCast_apply, ← Nat.cast_smul_eq_nsmul E, smul_sub,
    smul_smul, inv_mul_cancel₀ hm, one_smul]
  abel

theorem sb_kill (s : V →ₗ[E] V) (m : ℕ) (hs : s ^ m = 1) (w : V) :
    (normOp s m) ((s - 1) w) = 0 := by
  rw [← Module.End.mul_apply, sb_norm_right, hs, sub_self, LinearMap.zero_apply]

theorem sb_kill' (s : V →ₗ[E] V) (m : ℕ) (hs : s ^ m = 1) (w : V) :
    (s - 1) ((normOp s m) w) = 0 := by
  rw [← Module.End.mul_apply, sb_norm_left, hs, sub_self, LinearMap.zero_apply]

theorem sb_compl (s : V →ₗ[E] V) (m : ℕ) (hs : s ^ m = 1) (hm : (m : E) ≠ 0) :
    IsCompl (LinearMap.ker (s - 1)) (LinearMap.range (s - 1)) := by
  constructor
  · rw [Submodule.disjoint_def]
    rintro v hv ⟨w, rfl⟩
    have h1 := sb_norm_fix s _ hv m
    rw [sb_kill s m hs] at h1
    exact (smul_eq_zero.mp h1.symm).resolve_left hm
  · rw [codisjoint_iff, eq_top_iff]
    intro v _
    rw [sb_decomp s m hm v]
    refine Submodule.add_mem_sup ?_ ⟨_, rfl⟩
    rw [LinearMap.mem_ker, map_smul, sb_kill' s m hs, smul_zero]

end

theorem sb_main :
    (∀ {E V : Type*} [Field E] [AddCommGroup V] [Module E V]
      (s : V →ₗ[E] V) (m : ℕ),
      s ^ m = 1 → (m : E) ≠ 0 →
      IsCompl (LinearMap.ker (s - 1)) (LinearMap.range (s - 1)) ∧
      Function.Bijective (tameH0ToH1 s) ∧
      (∀ (F : V →ₗ[E] V) (q : ℕ),
        s.comp F = F.comp (s ^ q) →
        (s - 1).comp F = (F.comp (normOp s q)).comp (s - 1) ∧
        ∀ v ∈ LinearMap.ker (s - 1),
          F v ∈ LinearMap.ker (s - 1) ∧
          (F.comp (normOp s q)) v = (q : E) • F v)) ∧
    (∀ {E V : Type*} [Field E] [AddCommGroup V] [Module E V]
      (s : V →ₗ[E] V) (m : ℕ),
      s ^ m = 1 →
      (∀ k : ℕ, (cyclicDiff s m (k + 1)).comp (cyclicDiff s m k) = 0) ∧
      ((m : E) ≠ 0 →
        ∀ k : ℕ, 1 ≤ k →
          LinearMap.ker (cyclicDiff s m k) = LinearMap.range (cyclicDiff s m (k - 1)))) ∧
    (∀ {E V : Type*} [Field E] [AddCommGroup V] [Module E V] [Nontrivial V]
      (m : ℕ),
      (m : E) = 0 →
      (∀ k : ℕ, cyclicDiff (1 : V →ₗ[E] V) m k = 0) ∧
      (∀ k : ℕ, 1 ≤ k →
        LinearMap.range (cyclicDiff (1 : V →ₗ[E] V) m (k - 1)) <
          LinearMap.ker (cyclicDiff (1 : V →ₗ[E] V) m k))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro E V _ _ _ s m hs hm
    have hc := sb_compl s m hs hm
    refine ⟨hc, ?_, ?_⟩
    · have e := Submodule.quotientEquivOfIsCompl _ _ hc.symm
      constructor
      · intro a b hab
        have : (a : V) - b ∈ LinearMap.range (s - 1) := (Submodule.Quotient.eq _).mp hab
        have h2 : (a : V) - b ∈ LinearMap.ker (s - 1) := sub_mem a.2 b.2
        exact Subtype.ext (sub_eq_zero.mp
          ((Submodule.disjoint_def.mp hc.disjoint) _ h2 this))
      · intro x
        induction x using Submodule.Quotient.induction_on with
        | H v =>
          obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp (hc.sup_eq_top ▸ Submodule.mem_top (x := v))
          refine ⟨⟨a, ha⟩, ?_⟩
          show Submodule.Quotient.mk a = Submodule.Quotient.mk (a + b)
          rw [Submodule.Quotient.eq]
          simpa using neg_mem hb
    · intro F q hF
      have key : (s - 1).comp F = (F.comp (normOp s q)).comp (s - 1) := by
        have h1 : (s - 1) * F = F * (s ^ q - 1) := by
          rw [sub_mul, mul_sub, one_mul, mul_one]
          rw [← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp] at hF
          rw [hF]
        rw [← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp, h1,
          ← sb_norm_right, mul_assoc]
      refine ⟨key, fun v hv => ⟨?_, ?_⟩⟩
      · rw [LinearMap.mem_ker, ← LinearMap.comp_apply, key, LinearMap.comp_apply,
          LinearMap.mem_ker.mp hv, map_zero]
      · rw [LinearMap.comp_apply, sb_norm_fix s v hv, map_smul]
  · intro E V _ _ _ s m hs
    refine ⟨fun k => ?_, fun hm k hk => ?_⟩
    · ext w
      unfold cyclicDiff
      rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · have : ¬ (j + j + 1) % 2 = 0 := by omega
        rw [if_neg this, if_pos (by omega)]
        simp only [LinearMap.comp_apply, sb_kill s m hs, LinearMap.zero_apply]
      · have : (2 * j + 1 + 1) % 2 = 0 := by omega
        rw [if_pos this, if_neg (by omega)]
        simp only [LinearMap.comp_apply, sb_kill' s m hs, LinearMap.zero_apply]
    · unfold cyclicDiff
      rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · rw [if_pos (by omega), if_neg (by omega)]
        apply le_antisymm
        · intro v hv
          refine ⟨(m : E)⁻¹ • v, ?_⟩
          rw [map_smul, sb_norm_fix s v hv, smul_smul, inv_mul_cancel₀ hm, one_smul]
        · rintro _ ⟨w, rfl⟩
          exact LinearMap.mem_ker.mpr (sb_kill' s m hs w)
      · rw [if_neg (by omega), if_pos (by omega)]
        apply le_antisymm
        · intro v hv
          rw [sb_decomp s m hm v, LinearMap.mem_ker.mp hv, smul_zero, zero_add]
          exact ⟨_, rfl⟩
        · rintro _ ⟨w, rfl⟩
          exact LinearMap.mem_ker.mpr (sb_kill s m hs w)
  · intro E V _ _ _ _ m hm
    have h0 : ∀ k : ℕ, cyclicDiff (1 : V →ₗ[E] V) m k = 0 := by
      intro k
      unfold cyclicDiff
      split_ifs
      · exact sub_self _
      · have hn : ∀ n : ℕ, normOp (1 : V →ₗ[E] V) n = (n : V →ₗ[E] V) := by
          intro n
          induction n with
          | zero => simp [normOp]
          | succ n ih => rw [normOp, ih, one_pow]; push_cast; rfl
        rw [hn, ← map_natCast (algebraMap E (Module.End E V)), hm, map_zero]
    refine ⟨h0, fun k _ => ?_⟩
    rw [h0, h0, LinearMap.range_zero, LinearMap.ker_zero]
    exact bot_lt_top

end OMA.S_mo_368016

theorem OMA.solution : type_of% @OMA.S_mo_368016.main := OMA.S_mo_368016.sb_main
