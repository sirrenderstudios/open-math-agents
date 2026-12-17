-- Upstream: statements/mo-232846.lean (declaration OMA.S_mo_232846.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_232846
import Mathlib

open OMA.S_mo_232846

namespace OMA.S_mo_232846.Aux

def toACG (K : CupIAlg) : AddCommGroup K.Carrier :=
  letI : Zero K.Carrier := ⟨K.zero⟩
  letI : Add K.Carrier := ⟨K.add⟩
  letI : Neg K.Carrier := ⟨id⟩
  { add := K.add
    zero := K.zero
    neg := id
    add_assoc := K.add_assoc
    zero_add := K.zero_add
    add_zero := fun x => by
      show K.add x K.zero = x
      rw [K.add_comm, K.zero_add]
    add_comm := K.add_comm
    neg_add_cancel := K.add_self
    nsmul := nsmulRec
    zsmul := zsmulRec }

section
variable (K : CupIAlg)

theorem d_zero : K.d K.zero = K.zero := by
  have h := K.d_add K.zero K.zero
  rw [K.zero_add, K.add_self] at h
  exact h

theorem cup_zero_l (i : ℕ) (b : K.Carrier) : K.cup i K.zero b = K.zero := by
  have h := K.cup_add_left i K.zero K.zero b
  rw [K.zero_add, K.add_self] at h
  exact h

theorem cup_zero_r (i : ℕ) (b : K.Carrier) : K.cup i b K.zero = K.zero := by
  have h := K.cup_add_right i b K.zero K.zero
  rw [K.zero_add, K.add_self] at h
  exact h

theorem cob_add (a b : K.Carrier) (ha : IsCoboundary K a) (hb : IsCoboundary K b) :
    IsCoboundary K (K.add a b) := by
  obtain ⟨u, rfl⟩ := ha
  obtain ⟨v, rfl⟩ := hb
  exact ⟨K.add u v, K.d_add u v⟩

theorem cocyc (i : ℕ) (x : K.Carrier) (hx : IsCocycle K x) : IsCocycle K (K.cup i x x) := by
  unfold IsCocycle at *
  cases i with
  | zero => rw [K.d_cup_zero, hx, cup_zero_l, cup_zero_r, K.zero_add]
  | succ i => rw [K.d_cup_succ, hx, cup_zero_l, cup_zero_r, K.zero_add, K.add_self, K.zero_add]

/-- `u ⌣_m du + du ⌣_m u` is a coboundary. -/
theorem sym_cob (m : ℕ) (u : K.Carrier) :
    K.d (K.cup m u u) = K.add (K.cup m (K.d u) u) (K.cup m u (K.d u)) := by
  cases m with
  | zero => rw [K.d_cup_zero]
  | succ m => rw [K.d_cup_succ, K.add_self, K.add_comm _ K.zero, K.zero_add]

theorem dudu (i : ℕ) (u : K.Carrier) : IsCoboundary K (K.cup i (K.d u) (K.d u)) := by
  cases i with
  | zero =>
    refine ⟨K.cup 0 u (K.d u), ?_⟩
    rw [K.d_cup_zero, K.d_d, cup_zero_r, K.add_comm, K.zero_add]
  | succ j =>
    letI := toACG K
    refine ⟨K.add (K.cup (j + 1) u (K.d u)) (K.cup j u u), ?_⟩
    rw [K.d_add, K.d_cup_succ, sym_cob, K.d_d, cup_zero_r]
    change K.cup (j + 1) (K.d u) (K.d u) + 0 + (K.cup j u (K.d u) + K.cup j (K.d u) u) +
      (K.cup j (K.d u) u + K.cup j u (K.d u)) = K.cup (j + 1) (K.d u) (K.d u)
    have h2 : ∀ a : K.Carrier, a + a = 0 := K.add_self
    rw [add_zero, add_assoc, add_comm (K.cup j (K.d u) u), h2, add_zero]

theorem welldef (i : ℕ) (x y : K.Carrier) (hx : IsCocycle K x) (hc : Cohomologous K x y) :
    Cohomologous K (K.cup i x x) (K.cup i y y) := by
  obtain ⟨u, hu⟩ := hc
  letI := toACG K
  have h2 : ∀ a : K.Carrier, a + a = 0 := K.add_self
  have hy : y = x + K.d u := by
    rw [hu]; change y = x + (x + y); rw [← add_assoc, h2, zero_add]
  have c1 : IsCoboundary K (K.cup i x (K.d u) + K.cup i (K.d u) x) := by
    refine ⟨K.cup (i + 1) x (K.d u), ?_⟩
    rw [K.d_cup_succ, hx, K.d_d, cup_zero_l, cup_zero_r]
    show K.add (K.add K.zero K.zero) _ = K.add _ _
    rw [K.zero_add, K.zero_add]
  have c2 := dudu K i u
  have := cob_add K _ _ c1 c2
  unfold Cohomologous
  convert this using 1
  rw [hy]
  change K.cup i x x + K.cup i (x + K.d u) (x + K.d u) = _
  have e1 : K.cup i (x + K.d u) (x + K.d u) =
      K.cup i x x + K.cup i x (K.d u) + (K.cup i (K.d u) x + K.cup i (K.d u) (K.d u)) := by
    change K.cup i (K.add x (K.d u)) (K.add x (K.d u)) = K.add (K.add _ _) (K.add _ _)
    rw [K.cup_add_left, K.cup_add_right, K.cup_add_right]
  rw [e1]
  change _ = K.cup i x (K.d u) + K.cup i (K.d u) x + K.cup i (K.d u) (K.d u)
  rw [← add_assoc, ← add_assoc, ← add_assoc, h2, zero_add, add_assoc _ (K.cup i (K.d u) x)]

end

theorem part1 : Part1SteenrodOpsWellDefined := fun K i =>
  ⟨fun x hx => cocyc K i x hx, fun x y hx _ hc => welldef K i x y hx hc⟩

theorem cob_of_cohom (K : CupIAlg) (a b : K.Carrier) (ha : IsCoboundary K a)
    (h : Cohomologous K a b) : IsCoboundary K b := by
  have hc := cob_add K _ _ ha h
  have e : K.add a (K.add a b) = b := by rw [← K.add_assoc, K.add_self, K.zero_add]
  rwa [e] at hc

theorem qi_iff {K M : CupIAlg} (f : CupIMap K M) (hf : IsQuasiIso f) :
    HasVanishingHigherOps K ↔ HasVanishingHigherOps M := by
  constructor
  · intro hK i y hy
    obtain ⟨x, hx, hxy⟩ := hf.2 y hy
    obtain ⟨w, hw⟩ := hK i x hx
    have hfx : IsCocycle M (f.fn x) := by
      unfold IsCocycle at *; rw [← f.map_d, hx]
      have := f.map_add K.zero K.zero
      rw [K.zero_add, M.add_self] at this
      exact this
    refine cob_of_cohom M _ _ ⟨f.fn w, ?_⟩ (welldef M (i + 1) _ _ hfx hxy)
    rw [← f.map_d, hw, f.map_cup]
  · intro hM i x hx
    apply hf.1 _ (cocyc K (i + 1) x hx)
    rw [f.map_cup]
    apply hM
    unfold IsCocycle at *; rw [← f.map_d, hx]
    have := f.map_add K.zero K.zero
    rw [K.zero_add, M.add_self] at this
    exact this

theorem zig (K L : CupIAlg) (h : ZigzagQuasiIso K L) :
    (HasVanishingHigherOps K ↔ HasVanishingHigherOps L) := by
  induction h with
  | refl K => exact Iff.rfl
  | fwd f hf _ ih => exact (qi_iff f hf).trans ih
  | bwd f hf _ ih => exact (qi_iff f hf).symm.trans ih

theorem strict (A : CupIAlg) (hA : StrictBinaryData A) : HasVanishingHigherOps A := by
  intro i x _
  exact ⟨A.zero, by rw [d_zero, hA.2]⟩

end OMA.S_mo_232846.Aux

open OMA.S_mo_232846.Aux in
theorem OMA.solution : type_of% @OMA.S_mo_232846.main := by
  refine ⟨part1, ⟨strict, zig, fun K A hA hz => (zig K A hz).mpr (strict A hA)⟩, ?_⟩
  refine ⟨fun _ _ a b => a * b, ⟨fun _ a => one_mul a, fun _ a => mul_one a,
    fun _ _ a b => mul_comm a b, fun _ _ _ a b c => mul_assoc a b c,
    fun _ _ a b c => add_mul a b c, fun _ _ a b c => mul_add a b c⟩, ?_, ?_, ?_⟩
  · intro i k a b hab
    unfold square
    split_ifs with hk
    · rcases Nat.eq_zero_or_pos (2 * i - k) with h0 | h0
      · rw [h0]
        simp only [reducedCup]
        unfold SameClass at hab
        rw [Int.mul_emod, hab, ← Int.mul_emod]
      · obtain ⟨t, ht⟩ : ∃ t, 2 * i - k = t + 1 := ⟨2 * i - k - 1, by omega⟩
        rw [ht]; rfl
    · rfl
  · intro i k a hk
    unfold square
    rw [if_pos hk.le]
    obtain ⟨t, ht⟩ : ∃ t, 2 * i - k = t + 1 := ⟨2 * i - k - 1, by omega⟩
    rw [ht]; rfl
  · intro i _
    refine ⟨1, by norm_num [SameClass], ?_⟩
    unfold square
    rw [if_pos le_rfl, Nat.sub_self]
    simp [reducedCup, SameClass]
