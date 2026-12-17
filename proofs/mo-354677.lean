-- Upstream: statements/mo-354677.lean (declaration OMA.S_mo_354677.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_354677
import Mathlib

open OMA.S_mo_354677

namespace OMA.P_mo_354677

theorem gag_idem (G : GradedAbGroup) {n : Int} (s : G.carrier n) (h : s = G.add s s) :
    s = G.zero n := by
  calc s = G.add (G.add (G.neg s) s) s := by rw [G.add_left_neg, G.zero_add]
    _ = G.add (G.neg s) (G.add s s) := G.add_assoc _ _ _
    _ = G.add (G.neg s) s := by rw [← h]
    _ = G.zero n := G.add_left_neg _

theorem ab_idem (A : AbGroup) (s : A.carrier) (h : s = A.add s s) : s = A.zero := by
  calc s = A.add (A.add (A.neg s) s) s := by rw [A.add_left_neg, A.zero_add]
    _ = A.add (A.neg s) (A.add s s) := A.add_assoc _ _ _
    _ = A.add (A.neg s) s := by rw [← h]
    _ = A.zero := A.add_left_neg _

theorem smul_zero_left {R : GradedRing} (H : GradedModule R) {m n : Int} (x : H.carrier n) :
    H.smul (R.zero m) x = H.zero (m + n) := by
  apply gag_idem H.toGradedAbGroup
  have h1 := H.add_smul (R.zero m) (R.zero m) x
  rw [R.zero_add] at h1
  exact h1

theorem mul_zero_left (R : GradedRing) {m n : Int} (s : R.carrier n) :
    R.mul (R.zero m) s = R.zero (m + n) := by
  apply gag_idem R.toGradedAbGroup
  have h1 := R.add_mul (R.zero m) (R.zero m) s
  rw [R.zero_add] at h1
  exact h1

theorem mul_zero_right (R : GradedRing) {m n : Int} (r : R.carrier m) :
    R.mul r (R.zero n) = R.zero (m + n) := by
  apply gag_idem R.toGradedAbGroup
  have h1 := R.mul_add r (R.zero n) (R.zero n)
  rw [R.zero_add] at h1
  exact h1

theorem tr_zero (G : GradedAbGroup) {a b : Int} (h : a = b) (x : G.carrier a) :
    (h ▸ x = G.zero b) ↔ x = G.zero a := by
  subst h; rfl

theorem tr_zero' (G : GradedAbGroup) {a b : Int} (h : a = b) :
    (h ▸ G.zero a : G.carrier b) = G.zero b := by
  subst h; rfl

theorem part1 (F : StableHomotopyFramework) (H : GradedModule F.hzRing) (n : Int)
    (x : H.carrier n) : (restrictModule F.unitMap H).smul F.eta x = H.zero (1 + n) := by
  change H.smul (F.unitMap.toFun 1 F.eta) x = H.zero (1 + n)
  rw [F.hz_concentrated 1 (by decide) (F.unitMap.toFun 1 F.eta)]
  exact smul_zero_left H x

theorem part2 (F : StableHomotopyFramework) (M : GradedModule F.sphereRing)
    (hM : StablyEquivToAbelianGroupSpectrum F M) (n : Int) (x : M.carrier n) :
    M.smul F.eta x = M.zero (1 + n) := by
  obtain ⟨H, ⟨e⟩⟩ := hM
  have h := part1 F H n (e.toFun n x)
  rw [← e.left_inv _ (M.smul F.eta x), e.map_smul]
  refine (congrArg (e.invFun (1 + n)) h).trans ?_
  have h' := e.left_inv (1 + n) (M.zero (1 + n))
  rw [e.map_zero] at h'
  exact h'

/-! The slice construction. -/

section slice

variable (A : AbGroup) (d : Int)

theorem sc_pos {n : Int} (h : n = d) : sliceCarrier A.carrier d n = A.carrier := by
  simp [sliceCarrier, h]

theorem sc_neg {n : Int} (h : ¬ n = d) : sliceCarrier A.carrier d n = Unit := by
  simp [sliceCarrier, h]

def toA {n : Int} (x : sliceCarrier A.carrier d n) : A.carrier :=
  if h : n = d then cast (sc_pos A d h) x else A.zero

def ofA (n : Int) (a : A.carrier) : sliceCarrier A.carrier d n :=
  if h : n = d then cast (sc_pos A d h).symm a else cast (sc_neg A d h).symm ()

theorem toA_ofA (n : Int) (a : A.carrier) :
    toA A d (ofA A d n a) = if n = d then a else A.zero := by
  unfold toA ofA
  by_cases h : n = d
  · simp [h]
  · simp [h]

theorem toA_ne {n : Int} (h : ¬ n = d) (x : sliceCarrier A.carrier d n) :
    toA A d x = A.zero := by
  unfold toA; simp [h]

theorem ext {n : Int} (x y : sliceCarrier A.carrier d n) (hxy : toA A d x = toA A d y) :
    x = y := by
  by_cases h : n = d
  · unfold toA at hxy
    simp only [h, dite_true] at hxy
    exact (cast_inj _).mp hxy
  · exact (cast_inj (sc_neg A d h)).mp (Subsingleton.elim _ _)

theorem toA_tr {a b : Int} (h : a = b) (x : sliceCarrier A.carrier d a) :
    toA A d (h ▸ x : sliceCarrier A.carrier d b) = toA A d x := by
  subst h; rfl

def sliceGroup : GradedAbGroup where
  carrier := sliceCarrier A.carrier d
  zero n := ofA A d n A.zero
  add := fun {n} x y => ofA A d n (A.add (toA A d x) (toA A d y))
  neg := fun {n} x => ofA A d n (A.neg (toA A d x))
  add_assoc := by
    intro n a b c
    apply ext
    by_cases h : n = d <;> simp [toA_ofA, h, A.add_assoc]
  zero_add := by
    intro n a
    apply ext
    by_cases h : n = d <;> simp [toA_ofA, h, A.zero_add, toA_ne]
  add_zero := by
    intro n a
    apply ext
    by_cases h : n = d <;> simp [toA_ofA, h, A.add_zero, toA_ne]
  add_left_neg := by
    intro n a
    apply ext
    by_cases h : n = d <;> simp [toA_ofA, h, A.add_left_neg]
  add_comm := by
    intro n a b
    apply ext
    by_cases h : n = d <;> simp [toA_ofA, h, A.add_comm]

theorem toA_tr' {a b : Int} (h : a = b) (x : (sliceGroup A d).carrier a) :
    toA A d (h ▸ x : (sliceGroup A d).carrier b) = toA A d x := by
  subst h; rfl

variable (F : StableHomotopyFramework)
  (act0 : F.hzRing.carrier 0 → A.carrier → A.carrier)

def act' {m : Int} (r : F.hzRing.carrier m) (a : A.carrier) : A.carrier :=
  if h : m = 0 then act0 (h ▸ r) a else A.zero

theorem act'_zero_idx (r : F.hzRing.carrier 0) (a : A.carrier) :
    act' A F act0 r a = act0 r a := by
  simp [act']

theorem act'_ne {m : Int} (hm : ¬ m = 0) (r : F.hzRing.carrier m) (a : A.carrier) :
    act' A F act0 r a = A.zero := by
  simp [act', hm]

variable (h1 : ∀ a : A.carrier, act0 F.hzRing.one a = a)
  (h2 : ∀ r s : F.hzRing.carrier 0, ∀ a : A.carrier,
        act0 (F.hzRing.mul r s) a = act0 r (act0 s a))
  (h3 : ∀ (r : F.hzRing.carrier 0) (a b : A.carrier),
        act0 r (A.add a b) = A.add (act0 r a) (act0 r b))
  (h4 : ∀ (r s : F.hzRing.carrier 0) (a : A.carrier),
        act0 (F.hzRing.add r s) a = A.add (act0 r a) (act0 s a))

include h4 in
theorem act0_zl (a : A.carrier) : act0 (F.hzRing.zero 0) a = A.zero := by
  apply ab_idem
  have := h4 (F.hzRing.zero 0) (F.hzRing.zero 0) a
  rw [F.hzRing.zero_add] at this
  exact this

include h3 in
theorem act0_zr (r : F.hzRing.carrier 0) : act0 r A.zero = A.zero := by
  apply ab_idem
  have := h3 r A.zero A.zero
  rw [A.zero_add] at this
  exact this

include h4 in
theorem act'_zl {m : Int} (a : A.carrier) :
    act' A F act0 (F.hzRing.zero m) a = A.zero := by
  unfold act'
  split_ifs with hm
  · subst hm
    exact act0_zl A F act0 h4 a
  · rfl

include h3 in
theorem act'_zr {m : Int} (r : F.hzRing.carrier m) :
    act' A F act0 r A.zero = A.zero := by
  unfold act'
  split_ifs with hm
  · exact act0_zr A F act0 h3 _
  · rfl

include h1 h2 h3 h4 in
theorem stmt4 : ∃ M : GradedModule F.sphereRing,
        (∀ n : Int, M.carrier n = sliceCarrier A.carrier d n) ∧
        StablyEquivToAbelianGroupSpectrum F M := by
  let H : GradedModule F.hzRing :=
    { sliceGroup A d with
      smul := fun {m n} r x => ofA A d (m + n) (act' A F act0 r (toA A d x))
      one_smul := by
        intro n x
        apply ext
        first | rw [toA_tr'] | erw [toA_tr'] | erw [toA_tr]
        by_cases h : n = d
        · simp [toA_ofA, h, act'_zero_idx, h1]
        · simp only [toA_ofA, Int.zero_add, h, if_false]
          exact (toA_ne A d h x).symm
      mul_smul := by
        intro m n k r s x
        apply ext
        first | rw [toA_tr'] | erw [toA_tr'] | erw [toA_tr]
        simp only [toA_ofA]
        by_cases hm : m = 0
        · subst hm
          by_cases hn : n = 0
          · subst hn
            have e : act' A F act0 (F.hzRing.mul r s) (toA A d x)
                = act0 r (act0 s (toA A d x)) := h2 r s _
            rw [e]
            simp only [act'_zero_idx]
            by_cases hk : k = d <;> simp [hk]
          · rw [F.hz_concentrated n hn s, mul_zero_right, act'_zl A F act0 h4,
              act'_ne A F act0 hn, act'_zero_idx]
            simp only [Int.zero_add]
            split_ifs <;> simp [act0_zr A F act0 h3]
        · rw [F.hz_concentrated m hm r, mul_zero_left, act'_zl A F act0 h4,
            act'_zl A F act0 h4]
          split_ifs <;> rfl
      smul_add := by
        intro m n r x y
        apply ext
        simp only [sliceGroup, toA_ofA]
        by_cases hm : m = 0
        · subst hm
          simp only [act'_zero_idx]
          by_cases hn : n = d
          · simp [hn, h3]
          · simp [hn]
        · simp only [act'_ne A F act0 hm]
          split_ifs <;> simp [A.zero_add]
      add_smul := by
        intro m n r s x
        apply ext
        simp only [sliceGroup, toA_ofA]
        by_cases hm : m = 0
        · subst hm
          simp only [act'_zero_idx]
          by_cases hn : 0 + n = d
          · simp only [hn, if_true]
            exact h4 r s _
          · simp only [Int.zero_add] at hn
            simp [hn]
        · simp only [act'_ne A F act0 hm]
          split_ifs <;> simp [A.zero_add] }
  refine ⟨restrictModule F.unitMap H, fun n => rfl, H, ⟨?_⟩⟩
  exact
    { toFun := fun _ x => x
      invFun := fun _ x => x
      left_inv := fun _ _ => rfl
      right_inv := fun _ _ => rfl
      map_zero := fun _ => rfl
      map_add := fun _ _ => rfl
      map_smul := fun _ _ => rfl }

end slice

/-! A concrete framework. -/

theorem eqrec_const {a b : Int} (h : a = b) (x : Int) :
    (h ▸ x : (fun _ : Int => Int) b) = x := by
  subst h; rfl

def sphR : GradedRing where
  carrier := fun _ => Int
  zero := fun _ => (0 : Int)
  add := fun {_} (a b : Int) => a + b
  neg := fun {_} (a : Int) => -a
  add_assoc := fun {_} a b c => Int.add_assoc a b c
  zero_add := fun {_} a => Int.zero_add a
  add_zero := fun {_} a => Int.add_zero a
  add_left_neg := fun {_} a => Int.add_left_neg a
  add_comm := fun {_} a b => Int.add_comm a b
  one := (1 : Int)
  mul := fun {_ _} (a b : Int) => a * b
  mul_one := by
    intro m a
    exact (Int.mul_one a).trans (eqrec_const _ a).symm
  one_mul := by
    intro m a
    exact (Int.one_mul a).trans (eqrec_const _ a).symm
  mul_assoc := by
    intro m n k a b c
    exact (Int.mul_assoc a b c).trans (eqrec_const _ _).symm
  mul_add := fun {_ _} a b c => Int.mul_add a b c
  add_mul := fun {_ _} a b c => Int.add_mul a b c

def hzR : GradedRing where
  carrier := fun _ => Unit
  zero := fun _ => ()
  add := fun {_} _ _ => ()
  neg := fun {_} _ => ()
  add_assoc := fun {_} _ _ _ => rfl
  zero_add := fun {_} _ => rfl
  add_zero := fun {_} _ => rfl
  add_left_neg := fun {_} _ => rfl
  add_comm := fun {_} _ _ => rfl
  one := ()
  mul := fun {_ _} _ _ => ()
  mul_one := fun {_} _ => rfl
  one_mul := fun {_} _ => rfl
  mul_assoc := fun {_ _ _} _ _ _ => rfl
  mul_add := fun {_ _} _ _ _ => rfl
  add_mul := fun {_ _} _ _ _ => rfl

def frame : StableHomotopyFramework where
  sphereRing := sphR
  hzRing := hzR
  unitMap :=
    { toFun := fun _ _ => ()
      map_zero := fun _ => rfl
      map_add := fun _ _ => rfl
      map_one := rfl
      map_mul := fun _ _ => rfl }
  hz_concentrated := fun _ _ _ => rfl
  eta := (1 : Int)
  eta_ne_zero := by
    change (1 : Int) ≠ 0
    decide

end OMA.P_mo_354677

open OMA.P_mo_354677 in
theorem OMA.solution : type_of% @OMA.S_mo_354677.main := by
  refine ⟨part1, part2, ?_, ?_, ⟨frame⟩⟩
  · intro F hst
    have h := part2 F (sphereModule F) hst 0 F.sphereRing.one
    change F.sphereRing.mul F.eta F.sphereRing.one = F.sphereRing.zero (1 + 0) at h
    rw [F.sphereRing.mul_one] at h
    have key : ∀ (t : Int) (hh : 1 = t),
        (hh ▸ F.eta : F.sphereRing.carrier t) = F.sphereRing.zero t → False := by
      intro t hh
      subst hh
      exact F.eta_ne_zero
    exact key (1 + 0) (Int.add_zero 1).symm h
  · intro F A d act0 h1 h2 h3 h4
    exact stmt4 A d F act0 h1 h2 h3 h4
