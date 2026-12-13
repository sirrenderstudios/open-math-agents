-- Upstream: statements/mo-324134.lean (declaration OMA.S_mo_324134.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_324134
import Mathlib

open OMA.S_mo_324134

namespace OMA.Aux324134

instance acg (V : QVec) : AddCommGroup V.carrier :=
  letI : Add V.carrier := ⟨V.add⟩
  letI : Zero V.carrier := ⟨V.zero⟩
  letI : Neg V.carrier := ⟨V.neg⟩
  { AddGroup.ofLeftAxioms V.add_assoc V.zero_add V.add_left_neg with add_comm := V.add_comm }

instance md (V : QVec) : Module ℚ V.carrier :=
  letI : SMul ℚ V.carrier := ⟨V.smul⟩
  Module.ofMinimalAxioms V.smul_add V.add_smul V.mul_smul V.one_smul

theorem add_eq (V : QVec) (a b : V.carrier) : V.add a b = a + b := rfl
theorem zero_eq (V : QVec) : V.zero = 0 := rfl
theorem smul_eq (V : QVec) (r : ℚ) (a : V.carrier) : V.smul r a = r • a := rfl

variable (L : LInf3)

theorem l1a (a b : L.V.carrier) : L.l₁ (a + b) = L.l₁ a + L.l₁ b := L.l₁_add a b
theorem l1s (r : ℚ) (a : L.V.carrier) : L.l₁ (r • a) = r • L.l₁ a := L.l₁_smul r a
theorem l2a (a b c : L.V.carrier) : L.l₂ (a + b) c = L.l₂ a c + L.l₂ b c := L.l₂_add_left a b c
theorem l2s (r : ℚ) (a b : L.V.carrier) : L.l₂ (r • a) b = r • L.l₂ a b := L.l₂_smul_left r a b
theorem l2a' (a b c : L.V.carrier) : L.l₂ c (a + b) = L.l₂ c a + L.l₂ c b := by
  rw [L.l₂_comm, l2a, L.l₂_comm a c, L.l₂_comm b c]
theorem l2s' (r : ℚ) (a b : L.V.carrier) : L.l₂ b (r • a) = r • L.l₂ b a := by
  rw [L.l₂_comm, l2s, L.l₂_comm a b]
theorem l3a1 (a b c d : L.V.carrier) : L.l₃ (a + b) c d = L.l₃ a c d + L.l₃ b c d :=
  L.l₃_add_1 a b c d
theorem l3s1 (r : ℚ) (a b c : L.V.carrier) : L.l₃ (r • a) b c = r • L.l₃ a b c :=
  L.l₃_smul_1 r a b c
theorem l3a2 (a b c d : L.V.carrier) : L.l₃ c (a + b) d = L.l₃ c a d + L.l₃ c b d := by
  rw [L.l₃_swap12, l3a1, L.l₃_swap12 a c d, L.l₃_swap12 b c d]
theorem l3s2 (r : ℚ) (a b c : L.V.carrier) : L.l₃ b (r • a) c = r • L.l₃ b a c := by
  rw [L.l₃_swap12, l3s1, L.l₃_swap12 a b c]
theorem l3a3 (a b c d : L.V.carrier) : L.l₃ c d (a + b) = L.l₃ c d a + L.l₃ c d b := by
  rw [L.l₃_swap23, l3a2, L.l₃_swap23 c a d, L.l₃_swap23 c b d]
theorem l3s3 (r : ℚ) (a b c : L.V.carrier) : L.l₃ b c (r • a) = r • L.l₃ b c a := by
  rw [L.l₃_swap23, l3s2, L.l₃_swap23 b a c]

theorem l2z (b : L.V.carrier) : L.l₂ 0 b = 0 := by
  have := l2s L 0 0 b
  simpa using this
theorem l3z1 (b c : L.V.carrier) : L.l₃ 0 b c = 0 := by
  have := l3s1 L 0 0 b c
  simpa using this
theorem l3z2 (a c : L.V.carrier) : L.l₃ a 0 c = 0 := by
  rw [L.l₃_swap12, l3z1]

theorem p1 (x y : L.V.carrier) :
    mcCurv L (L.V.add x y) =
      L.V.add (L.V.add (L.V.add (mcCurv L x) (twist1 L x y))
                       (L.V.smul (1 / 2) (twist2 L x y y)))
              (L.V.smul (1 / 6) (L.l₃ y y y)) := by
  simp only [mcCurv, twist1, twist2, add_eq, zero_eq, smul_eq, l1a, l1s, l2a, l2a', l2s, l2s',
    l3a1, l3a2, l3a3, l3s1, l3s2, l3s3, L.l₂_comm, L.l₃_swap12, L.l₃_swap23]
  module

theorem p4a (x y : L.V.carrier) :
    L.V.add (twist1 L x (twist1 L x y)) (twist2 L x (mcCurv L x) y) = L.V.zero := by
  have e1 := L.st1 y
  have e2 := L.st2 x y
  have e3 := L.st3 x x y
  have e4 := L.st4 x x x y
  have e5 := L.st5 x x x x y
  simp only [mcCurv, twist1, twist2, add_eq, zero_eq, smul_eq, l1a, l1s, l2a, l2a', l2s, l2s',
    l3a1, l3a2, l3a3, l3s1, l3s2, l3s3, L.l₂_comm, L.l₃_swap12, L.l₃_swap23] at e1 e2 e3 e4 e5 ⊢
  linear_combination (norm := module) e1 + e2 + (1 / 2 : ℚ) • e3 + (1 / 6 : ℚ) • e4
    + (1 / 24 : ℚ) • e5

theorem p4b (x y z : L.V.carrier) :
    L.V.add (L.V.add (L.V.add (twist1 L x (twist2 L x y z))
                              (twist2 L x (twist1 L x y) z))
                     (twist2 L x y (twist1 L x z)))
            (L.l₃ (mcCurv L x) y z) = L.V.zero := by
  have e2 := L.st2 y z
  have e3 := L.st3 x y z
  have e4 := L.st4 x x y z
  have e5 := L.st5 x x x y z
  simp only [mcCurv, twist1, twist2, add_eq, zero_eq, smul_eq, l1a, l1s, l2a, l2a', l2s, l2s',
    l3a1, l3a2, l3a3, l3s1, l3s2, l3s3, L.l₂_comm, L.l₃_swap12, L.l₃_swap23] at e2 e3 e4 e5 ⊢
  linear_combination (norm := module) e2 + e3 + (1 / 2 : ℚ) • e4 + (1 / 6 : ℚ) • e5

def exV : QVec where
  carrier := ℚ × ℚ
  zero := 0
  add := fun a b => a + b
  neg := fun a => -a
  smul := fun r a => r • a
  add_assoc := fun a b c => add_assoc a b c
  zero_add := fun a => zero_add a
  add_comm := fun a b => add_comm a b
  add_left_neg := fun a => neg_add_cancel a
  one_smul := fun a => one_smul ℚ a
  mul_smul := fun r s a => mul_smul r s a
  smul_add := fun r a b => smul_add r a b
  add_smul := fun r s a => add_smul r s a

def exL : LInf3 where
  V := exV
  l₁ := fun _ => (0 : ℚ × ℚ)
  l₂ := fun _ _ => (0 : ℚ × ℚ)
  l₃ := fun a b c => ((0 : ℚ), a.1 * b.1 * c.1)
  l₁_add := by intros; refine Prod.ext ?_ ?_ <;> simp [exV]
  l₁_smul := by intros; refine Prod.ext ?_ ?_ <;> simp [exV]
  l₂_comm := by intros; rfl
  l₂_add_left := by intros; refine Prod.ext ?_ ?_ <;> simp [exV]
  l₂_smul_left := by intros; refine Prod.ext ?_ ?_ <;> simp [exV]
  l₃_swap12 := fun (a b c : ℚ × ℚ) =>
    show ((0 : ℚ), a.1 * b.1 * c.1) = ((0 : ℚ), b.1 * a.1 * c.1) by rw [mul_comm a.1 b.1]
  l₃_swap23 := fun (a b c : ℚ × ℚ) =>
    show ((0 : ℚ), a.1 * b.1 * c.1) = ((0 : ℚ), a.1 * c.1 * b.1) by rw [mul_right_comm]
  l₃_add_1 := fun (a b c d : ℚ × ℚ) =>
    show ((0 : ℚ), (a + b).1 * c.1 * d.1) = ((0 : ℚ), a.1 * c.1 * d.1) + ((0 : ℚ), b.1 * c.1 * d.1) by
      simp [add_mul]
  l₃_smul_1 := fun (r : ℚ) (a b c : ℚ × ℚ) =>
    show ((0 : ℚ), (r • a).1 * b.1 * c.1) = r • ((0 : ℚ), a.1 * b.1 * c.1) by
      simp [mul_assoc]
  st1 := by intros; rfl
  st2 := by intros; refine Prod.ext ?_ ?_ <;> simp [exV]
  st3 := by intros; refine Prod.ext ?_ ?_ <;> simp [exV]
  st4 := by intros; refine Prod.ext ?_ ?_ <;> simp [exV]
  st5 := by intros; refine Prod.ext ?_ ?_ <;> simp [exV]

end OMA.Aux324134

open OMA.Aux324134

theorem OMA.solution : type_of% @OMA.S_mo_324134.main := by
  refine ⟨p1, ?_, ?_, ?_, ?_⟩
  · intro L x y h
    unfold IsStrictMC at h
    unfold IsHomotopyMC
    have hm : mcCurv L x = L.V.smul (1 / 6) (L.l₃ x x x) := by
      unfold mcCurv
      rw [h, L.V.zero_add]
    rw [p1 L x y, hm]
  · intro L x y h
    unfold IsHomotopyMC at h ⊢
    rw [p1 L x y, h, L.V.zero_add]
  · intro L x
    refine ⟨p4a L x, p4b L x, ?_⟩
    intro h
    unfold IsHomotopyMC at h
    constructor
    · intro y
      have := p4a L x y
      rw [h] at this
      simp only [twist2, add_eq, zero_eq, l2z, l3z2, add_zero] at this ⊢
      exact this
    · intro y z
      have := p4b L x y z
      rw [h] at this
      simp only [add_eq, zero_eq, l3z1, add_zero] at this ⊢
      exact this
  · refine ⟨exL, ((1 : ℚ), (0 : ℚ)), ((-1 : ℚ), (0 : ℚ)), ?_, ?_, ?_, ?_, ?_⟩
    · intro h
      have := congrArg (Prod.fst : ℚ × ℚ → ℚ) h
      simp [exL, exV] at this
    · intro h
      have := congrArg (Prod.fst : ℚ × ℚ → ℚ) h
      simp [exL, exV] at this
    · simp [IsStrictMC, exL, exV]
    · simp [IsHomotopyMC, mcCurv, exL, exV]
    · simp [IsHomotopyMC, mcCurv, exL, exV]
