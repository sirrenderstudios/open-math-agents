-- Upstream: statements/mo-280693.lean (declaration OMA.S_mo_280693.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_280693
import Mathlib

open OMA.S_mo_280693

namespace OMA.H280693

lemma formula (C : Calculus) (d : Nat) (Y : SmoothPiece C d) (n : Int) :
    Y.shriek n = C.shift (-2 * (d : Int)) (C.twist (n - (d : Int)) Y.motive) := by
  rw [Y.projection, Y.purity, C.commute, C.twist_add, ← sub_eq_add_neg]

lemma eff_of_le (C : Calculus) (d : Nat) (Y : SmoothPiece C d) (n : Int)
    (h : (d : Int) ≤ n) : C.eff (Y.shriek n) := by
  rw [formula]
  exact C.shift_eff _ _ (C.twist_eff _ _ (by omega) Y.effective)

lemma le_of_eff (C : Calculus) (r : Row C) (n : Int)
    (h : C.eff (r.whole.shriek n)) : (r.dim : Int) ≤ n := by
  by_contra hlt
  rw [formula, ← C.shift_zero (C.twist _ _)] at h
  have h2 := C.shift_eff (2 * (r.dim : Int)) _ h
  rw [C.shift_add, C.shift_add] at h2
  have e1 : 2 * (r.dim : Int) + -2 * (r.dim : Int) + 0 = 0 := by ring
  rw [e1, C.shift_zero] at h2
  have hs := C.negative ((r.dim : Int) - n) _ (by omega) h2
  rw [C.twist_add] at hs
  have e2 : (r.dim : Int) - n + (n - (r.dim : Int)) = 0 := by ring
  rw [e2, C.twist_zero] at hs
  have := hs.elim (r.degree_zero.symm 0) (r.degree_zero.symm 1)
  simp at this

def model : Calculus where
  Obj := Int
  shift _ E := E
  twist a E := E + a
  zero := 0
  direct E F := min E F
  eff E := 0 ≤ E
  H00 E := {k : Int // E ≠ 0 → k = 0}
  shift_zero _ := rfl
  shift_add _ _ _ := rfl
  twist_zero E := by simp
  twist_add a b E := by ring
  commute _ _ _ := rfl
  zero_eff := le_refl _
  sum_eff E F := le_min_iff
  shift_eff _ _ h := h
  twist_eff m E hm hE := by show (0 : Int) ≤ E + m; exact Int.add_nonneg hE hm
  negative m E hm hE := ⟨fun a b => Subtype.ext ((a.2 (by omega)).trans (b.2 (by omega)).symm)⟩

def piece (d : Nat) : SmoothPiece model d where
  motive := (0 : Int)
  shriek n := (0 : Int) + -(d : Int) + n
  effective := le_refl (0 : Int)
  purity := by show (0 : Int) + -(d : Int) + 0 = 0 + -(d : Int); ring
  projection n := by show (0 : Int) + -(d : Int) + n = 0 + -(d : Int) + 0 + n; ring

def row (d : Nat) : Row model where
  dim := d
  whole := piece d
  inside := piece d
  degree_zero :=
    { toFun := fun k => k.1
      invFun := fun k => ⟨k, fun h => (h rfl).elim⟩
      left_inv := fun k => rfl
      right_inv := fun k => rfl }

end OMA.H280693

theorem OMA.solution : type_of% @OMA.S_mo_280693.main := by
  refine ⟨OMA.H280693.formula, fun C rows n => ?_, ⟨OMA.H280693.model, fun d => ⟨OMA.H280693.row d, rfl⟩⟩⟩
  induction rows with
  | nil => exact ⟨⟨fun _ r hr => absurd hr (List.not_mem_nil), fun _ => C.zero_eff⟩,
      fun _ => C.zero_eff⟩
  | cons r rs ih =>
    have hw : C.eff (r.whole.shriek n) ↔ (r.dim : Int) ≤ n :=
      ⟨OMA.H280693.le_of_eff C r n, OMA.H280693.eff_of_le C _ r.whole n⟩
    simp only [total, C.sum_eff, List.mem_cons, forall_eq_or_imp, hw, ih.1]
    refine ⟨trivial, fun ⟨h1, h2⟩ => ⟨OMA.H280693.eff_of_le C _ r.inside n h1, ?_⟩⟩
    exact ih.2 (ih.1.mpr h2)
