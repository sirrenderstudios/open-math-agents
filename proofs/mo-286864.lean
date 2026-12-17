-- Upstream: statements/mo-286864.lean (declaration OMA.S_mo_286864.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_286864
import Mathlib

open OMA.S_mo_286864

namespace OMA.H286864

theorem add_zero' (A : F2Alg) (x : A.carrier) : A.add x A.zero = x := by
  rw [A.add_comm, A.zero_add]

theorem mul_zero' (A : F2Alg) (x : A.carrier) : A.mul x A.zero = A.zero := by
  have h := A.left_distrib x A.zero A.zero
  rw [A.zero_add, A.add_self] at h
  exact h

theorem zero_mul' (A : F2Alg) (x : A.carrier) : A.mul A.zero x = A.zero := by
  rw [A.mul_comm, mul_zero']

/-- The automorphism sending the generator to itself plus epsilon. -/
def shiftAuto : Auto dualF2Alg where
  f x := (dualF2Alg.add x.1 (dualF2Alg.mul x.2 dualEps), x.2)
  inv x := (dualF2Alg.add x.1 (dualF2Alg.mul x.2 dualEps), x.2)
  left := fun ⟨⟨a0, a1⟩, ⟨b0, b1⟩⟩ => by
    cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;> rfl
  right := fun ⟨⟨a0, a1⟩, ⟨b0, b1⟩⟩ => by
    cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;> rfl
  scalar := fun ⟨a0, a1⟩ => by
    cases a0 <;> cases a1 <;> rfl
  add := fun ⟨⟨a0, a1⟩, ⟨b0, b1⟩⟩ ⟨⟨c0, c1⟩, ⟨d0, d1⟩⟩ => by
    cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;>
      cases c0 <;> cases c1 <;> cases d0 <;> cases d1 <;> rfl
  mul := fun ⟨⟨a0, a1⟩, ⟨b0, b1⟩⟩ ⟨⟨c0, c1⟩, ⟨d0, d1⟩⟩ => by
    cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;>
      cases c0 <;> cases c1 <;> cases d0 <;> cases d1 <;> rfl

end OMA.H286864

open OMA.H286864 in
theorem OMA.solution : type_of% @OMA.S_mo_286864.main := by
  refine ⟨fun A g => ?_, fun A B u g h hu => ?_, ⟨shiftAuto, fun h => ?_⟩⟩
  · have hsq : times A (gen A) (gen A) = (A.zero, A.zero) := by
      simp only [times, gen, mul_zero', zero_mul', A.zero_add]
    have h1 := g.mul (gen A) (gen A)
    rw [hsq, g.scalar] at h1
    have h2 := congrArg Prod.fst h1
    simp only [times] at h2
    exact h2.symm
  · have h1 := hu (gen A)
    simp only [gen, u.zero, u.one] at h1
    have h2 := congrArg Prod.fst h1
    exact h2.symm
  · have : entry dualF2Alg shiftAuto = dualEps := rfl
    rw [this] at h
    exact absurd (congrArg DualF2.c1 h) (by decide)
