import OMAStatements.S_mo_322474
import Mathlib

open OMA.S_mo_322474

theorem OMA.solution : type_of% @OMA.S_mo_322474.main := by
  intro M N _ _ T hT
  have e1 : ∀ x y z : M, cr2 T (x + y) z - cr2 T x z - cr2 T y z = cr3 T x y z := by
    intro x y z; simp only [cr2, cr3]; abel
  have e2 : ∀ x y z : M, cr2 T x (y + z) - cr2 T x y - cr2 T x z = cr3 T x y z := by
    intro x y z; simp only [cr2, cr3, add_assoc]; abel
  refine ⟨⟨fun h x y z => by rw [← e1 x y z, h.1 x y z]; abel,
    fun h => ⟨fun x y z => ?_, fun x y z => ?_⟩⟩,
    ⟨fun x y => by simp only [cr2, add_comm x y]; abel, fun x => by simp [cr2, hT],
      fun y => by simp [cr2, hT]⟩, fun h3 n x => ?_⟩
  · have h0 := e1 x y z
    rw [h] at h0
    exact sub_eq_iff_eq_add'.1 (sub_eq_zero.1 h0)
  · have h0 := e2 x y z
    rw [h] at h0
    exact sub_eq_iff_eq_add'.1 (sub_eq_zero.1 h0)
  · have A : ∀ a b z : M, cr2 T (a + b) z = cr2 T a z + cr2 T b z := fun a b z => by
      have h0 := e1 a b z
      rw [h3] at h0
      exact sub_eq_iff_eq_add'.1 (sub_eq_zero.1 h0)
    have B : ∀ k : ℕ, cr2 T (k • x) x = k • cr2 T x x := by
      intro k
      induction k with
      | zero => simp [cr2, hT]
      | succ k ih => rw [succ_nsmul, A, ih, succ_nsmul]
    induction n with
    | zero => simp [hT]
    | succ n ih =>
      have h1 : T ((n + 1) • x) = cr2 T (n • x) x + T (n • x) + T x := by
        rw [succ_nsmul]; simp only [cr2]; abel
      have hc : (n + 1).choose 2 = n + n.choose 2 := by
        rw [Nat.choose_succ_succ', Nat.choose_one_right]
      rw [h1, B, ih, hc, add_smul n (n.choose 2), succ_nsmul]
      abel
