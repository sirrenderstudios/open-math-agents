-- Upstream: statements/mo-422515.lean (declaration OMA.S_mo_422515.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_422515
import Mathlib

open OMA.S_mo_422515

namespace OMA.Aux_mo_422515

theorem num_inj {D : Type} (M : Arithmetic D) (hM : Peano M) :
    Function.Injective (numeral M) := by
  intro a
  induction a with
  | zero =>
    intro b hb
    cases b with
    | zero => rfl
    | succ b => exact absurd hb.symm (hM.2.1 _)
  | succ a ih =>
    intro b hb
    cases b with
    | zero => exact absurd hb (hM.2.1 _)
    | succ b => exact congrArg (· + 1) (ih (hM.1 hb))

theorem num_surj {D : Type} (M : Arithmetic D) (hM : Peano M) :
    Function.Surjective (numeral M) := by
  intro d
  exact hM.2.2.2.2.2.2 (fun d => ∃ n, numeral M n = d) ⟨0, rfl⟩
    (fun x ⟨n, hn⟩ => ⟨n + 1, by rw [← hn]; rfl⟩) d

theorem num_add {D : Type} (M : Arithmetic D) (hM : Peano M) (a b : ℕ) :
    numeral M (a + b) = M.add (numeral M a) (numeral M b) := by
  induction b with
  | zero => exact (hM.2.2.1 _).symm
  | succ b ih =>
    show M.succ (numeral M (a + b)) = M.add (numeral M a) (M.succ (numeral M b))
    rw [ih, hM.2.2.2.1]

theorem num_mul {D : Type} (M : Arithmetic D) (hM : Peano M) (a b : ℕ) :
    numeral M (a * b) = M.mul (numeral M a) (numeral M b) := by
  induction b with
  | zero => exact (hM.2.2.2.2.1 _).symm
  | succ b ih =>
    show numeral M (a * b + a) = M.mul (numeral M a) (M.succ (numeral M b))
    rw [hM.2.2.2.2.2.1, num_add M hM, ih]

theorem transfer {D : Type} (M : Arithmetic D) (hM : Peano M) :
    ∀ (φ : Formula) (x : ℕ → ℕ) (y : ℕ → D) (X : ℕ → ℕ → Prop) (Y : ℕ → D → Prop),
      (∀ i, y i = numeral M (x i)) → (∀ i m, X i m ↔ Y i (numeral M m)) →
      (holds standard φ x X ↔ holds M φ y Y) := by
  have inj := num_inj M hM
  intro φ
  induction φ with
  | falsum => intro x y X Y _ _; exact Iff.rfl
  | eq i j =>
    intro x y X Y hy _
    show x i = x j ↔ y i = y j
    rw [hy, hy]; exact inj.eq_iff.symm
  | zero i =>
    intro x y X Y hy _
    show x i = 0 ↔ y i = M.zero
    rw [hy]
    exact (inj.eq_iff (b := 0)).symm
  | succ i j =>
    intro x y X Y hy _
    show x i + 1 = x j ↔ M.succ (y i) = y j
    rw [hy, hy]
    exact (inj.eq_iff (a := x i + 1)).symm
  | add i j k =>
    intro x y X Y hy _
    show x i + x j = x k ↔ M.add (y i) (y j) = y k
    rw [hy, hy, hy, ← num_add M hM]
    exact inj.eq_iff.symm
  | mul i j k =>
    intro x y X Y hy _
    show x i * x j = x k ↔ M.mul (y i) (y j) = y k
    rw [hy, hy, hy, ← num_mul M hM]
    exact inj.eq_iff.symm
  | mem i j =>
    intro x y X Y hy hX
    show X j (x i) ↔ Y j (y i)
    rw [hy]; exact hX j (x i)
  | imp p q ihp ihq =>
    intro x y X Y hy hX
    show (holds standard p x X → holds standard q x X) ↔ (holds M p y Y → holds M q y Y)
    rw [ihp x y X Y hy hX, ihq x y X Y hy hX]
  | allNum i p ih =>
    intro x y X Y hy hX
    show (∀ a : ℕ, holds standard p (Function.update x i a) X) ↔
      ∀ d : D, holds M p (Function.update y i d) Y
    have key : ∀ a, holds standard p (Function.update x i a) X ↔
        holds M p (Function.update y i (numeral M a)) Y := by
      intro a
      apply ih _ _ X Y _ hX
      intro j
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj, hy]
    constructor
    · intro h d
      obtain ⟨a, rfl⟩ := num_surj M hM d
      exact (key a).1 (h a)
    · intro h a
      exact (key a).2 (h _)
  | allSet i p ih =>
    intro x y X Y hy hX
    show (∀ P : ℕ → Prop, holds standard p x (Function.update X i P)) ↔
      ∀ Q : D → Prop, holds M p y (Function.update Y i Q)
    constructor
    · intro h Q
      refine (ih x y _ _ hy ?_).1 (h (fun m => Q (numeral M m)))
      intro j m
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj, hX]
    · intro h P
      refine (ih x y _ _ hy ?_).2 (h (fun d => ∃ m, numeral M m = d ∧ P m))
      intro j m
      by_cases hj : j = i
      · subst hj
        simp only [Function.update_self]
        constructor
        · intro hm; exact ⟨m, rfl, hm⟩
        · rintro ⟨m', hm', hP⟩; rwa [inj hm'] at hP
      · simp [hj, hX]

theorem std_peano : Peano standard := by
  refine ⟨fun a b h => Nat.succ_injective h, fun x h => Nat.succ_ne_zero x h,
    fun x => rfl, fun x y => rfl, fun x => rfl, fun x y => rfl, ?_⟩
  intro P h0 hs x
  induction x with
  | zero => exact h0
  | succ n ih => exact hs n ih

theorem std_num (n : ℕ) : numeral standard n = n := by
  induction n with
  | zero => rfl
  | succ n ih => show Nat.succ (numeral standard n) = n + 1; rw [ih]

end OMA.Aux_mo_422515

open OMA.Aux_mo_422515 in
theorem OMA.solution : type_of% @OMA.S_mo_422515.main := by
  intro p n
  constructor
  · intro h
    have := h ℕ standard std_peano
    simpa only [std_num] using this
  · intro h D M hM
    exact (transfer M hM p (fun _ => n) (fun _ => numeral M n) (fun _ _ => False)
      (fun _ _ => False) (fun _ => rfl) (fun _ _ => Iff.rfl)).1 h
