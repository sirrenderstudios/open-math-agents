-- Upstream: statements/mo-165712.lean (declaration OMA.S_mo_165712.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_165712
import Mathlib

open OMA.S_mo_165712

namespace OMA.Aux_mo_165712

theorem add_zero' (R : F2Ring) (a : R.Carrier) : R.add a R.zero = a := by
  rw [R.add_comm]; exact R.zero_add a

theorem mul_zero' (R : F2Ring) (a : R.Carrier) : R.mul a R.zero = R.zero := by
  rw [R.mul_comm]; exact R.zero_mul a

theorem sum_zero (R : F2Ring) : ∀ (m : Nat) (f : Nat → R.Carrier),
    (∀ i, i < m → f i = R.zero) → sumRange R m f = R.zero := by
  intro m
  induction m with
  | zero => intro f _; rfl
  | succ m ih =>
    intro f hf
    show R.add (sumRange R m f) (f m) = R.zero
    rw [ih f (fun i hi => hf i (by omega)), hf m (by omega), R.zero_add]

theorem sum_succ (R : F2Ring) : ∀ (m : Nat) (f : Nat → R.Carrier),
    sumRange R (m + 1) f = R.add (f 0) (sumRange R m (fun i => f (i + 1))) := by
  intro m
  induction m with
  | zero => intro f; show R.add R.zero (f 0) = R.add (f 0) R.zero; rw [R.zero_add, add_zero']
  | succ m ih =>
    intro f
    show R.add (sumRange R (m + 1) f) (f (m + 1)) =
      R.add (f 0) (R.add (sumRange R m (fun i => f (i + 1))) (f (m + 1)))
    rw [ih f, R.add_assoc]

theorem sum_two (R : F2Ring) (m : Nat) (g : Nat → R.Carrier) (hg : g (m + 1) = g 0) :
    sumRange R (m + 2) g = sumRange R m (fun i => g (i + 1)) := by
  rw [sum_succ R (m + 1) g]
  show R.add (g 0) (R.add (sumRange R m (fun i => g (i + 1))) (g (m + 1))) = _
  rw [hg, R.add_comm (sumRange R m _) (g 0), ← R.add_assoc, R.add_self, R.zero_add]

theorem sum_even (R : F2Ring) : ∀ (r : Nat) (g : Nat → R.Carrier),
    (∀ i, i < 2 * r → g i = g (2 * r - 1 - i)) → sumRange R (2 * r) g = R.zero := by
  intro r
  induction r with
  | zero => intro g _; rfl
  | succ r ih =>
    intro g hg
    have e : 2 * (r + 1) = 2 * r + 2 := by ring
    rw [e, sum_two R (2 * r) g (by rw [hg 0 (by omega)]; congr 1)]
    apply ih
    intro i hi
    rw [hg (i + 1) (by omega)]
    congr 1; omega

theorem sum_odd (R : F2Ring) : ∀ (r : Nat) (g : Nat → R.Carrier),
    (∀ i, i < 2 * r + 1 → g i = g (2 * r - i)) → sumRange R (2 * r + 1) g = g r := by
  intro r
  induction r with
  | zero => intro g _; show R.add R.zero (g 0) = g 0; exact R.zero_add _
  | succ r ih =>
    intro g hg
    have e : 2 * (r + 1) + 1 = (2 * r + 1) + 2 := by ring
    rw [e, sum_two R (2 * r + 1) g (by rw [hg 0 (by omega)]; congr 1)]
    rw [ih (fun i => g (i + 1))]
    intro i hi
    show g (i + 1) = g (2 * r - i + 1)
    rw [hg (i + 1) (by omega)]
    congr 1; omega

end OMA.Aux_mo_165712

open OMA.Aux_mo_165712 in
theorem OMA.solution : type_of% @OMA.S_mo_165712.main := by
  have p1 : ∀ (R : F2Ring) (n : Nat) (M : OrientedMappingTorusSW R n) (k : Nat),
      M.total k = M.vert k := by
    intro R n M k
    rw [M.bundle_split k]
    show R.add (sumRange R k _) (R.mul (M.vert k) (trivialLineSW R (k - k))) = M.vert k
    rw [sum_zero R k _ ?_, R.zero_add, Nat.sub_self]
    · show R.mul (M.vert k) R.one = M.vert k
      rw [R.mul_comm]; exact R.one_mul _
    · intro i hi
      obtain ⟨j, hj⟩ : ∃ j, k - i = j + 1 := ⟨k - i - 1, by omega⟩
      show R.mul (M.vert i) (trivialLineSW R (k - i)) = R.zero
      rw [hj]; exact mul_zero' R _
  have p3 : ∀ (R : F2Ring) (w : Nat → R.Carrier) (r : Nat),
      whitneySum R w w (2 * r + 1) = R.zero ∧
      whitneySum R w w (2 * r) = R.mul (w r) (w r) := by
    intro R w r
    constructor
    · show sumRange R (2 * r + 1 + 1) _ = R.zero
      have e : 2 * r + 1 + 1 = 2 * (r + 1) := by ring
      rw [e]
      apply sum_even
      intro i hi
      show R.mul (w i) (w (2 * r + 1 - i)) = R.mul (w (2 * (r + 1) - 1 - i))
        (w (2 * r + 1 - (2 * (r + 1) - 1 - i)))
      rw [R.mul_comm]
      congr 2 <;> omega
    · show sumRange R (2 * r + 1) _ = _
      rw [sum_odd]
      · show R.mul (w r) (w (2 * r - r)) = _
        congr 2; omega
      · intro i hi
        show R.mul (w i) (w (2 * r - i)) = R.mul (w (2 * r - i)) (w (2 * r - (2 * r - i)))
        rw [R.mul_comm]
        congr 2; omega
  refine ⟨p1, ?_, p3, ?_⟩
  · intro R n M k hk
    rw [p1]; exact M.vert_rank k hk
  · intro R n M k
    have e : pontryaginMod2 R M.total k = R.mul (M.total (2 * k)) (M.total (2 * k)) := by
      show whitneySum R M.total M.total (4 * k) = _
      have e4 : 4 * k = 2 * (2 * k) := by ring
      rw [e4]; exact (p3 R M.total (2 * k)).2
    refine ⟨e, fun hk => ?_⟩
    rw [e, p1, M.vert_rank _ hk]; exact R.zero_mul _
