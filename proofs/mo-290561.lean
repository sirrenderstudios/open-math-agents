-- Upstream: statements/mo-290561.lean (declaration OMA.S_mo_290561.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_290561
import Mathlib

open OMA.S_mo_290561

theorem OMA.solution : type_of% @OMA.S_mo_290561.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R _ C E F
    obtain ⟨a, b, h2, h3⟩ := C
    simp only [chernChar, whitneySum, chowAdd, ChowClass.mk.injEq]
    refine ⟨trivial, trivial, by ring, by ring⟩
  · intro R _ C E
    obtain ⟨a, b, h2, h3⟩ := C
    obtain ⟨rk, c1, c2, c3⟩ := E
    simp only [chernChar, chernFromChar, BundleChern.mk.injEq]
    refine ⟨trivial, trivial, ?_, ?_⟩
    · linear_combination c2 * h2
    · linear_combination (a*b*(9*b*c1^3 - 18*b*c1*c2 + 18*b*c3 - 3*c1^3 + 6*c1*c2) + 3*b*(-a*b*c1^3 - 2*a*b*(c1^3 - 3*c1*c2 + 3*c3) + a*c1*(c1^2 - 2*c2) + c3)) * h2 + (-a*b*c1^3 - 2*a*b*(c1^3 - 3*c1*c2 + 3*c3) + a*b*(3*c1^3 - 6*c1*c2 + 6*c3) + a*c1*(c1^2 - 2*c2) + c3) * h3
  · intro R _ C X
    obtain ⟨a, b, h2, h3⟩ := C
    obtain ⟨d0, d1, d2, d3⟩ := X
    simp only [chernChar, chernFromChar, ChowClass.mk.injEq]
    refine ⟨trivial, trivial, ?_, ?_⟩
    · linear_combination (-a*d1^2 + d2) * h2
    · linear_combination (a^2*b^2*(54*a*b^2*d1^3 - 54*a*b*d1^3 + 27*b^2*d1^3 - 9*b*d1^3 + 108*b*d3) + 9*b^2*(2*a + 1)*(-a*b*(3*a*b*d1^3 + d1^3 - 3*d1*d2 - 3*d1*(a*d1^2 - d2) + 6*d3) + d3)) * h2 + (a^2*b^2*(9*b*d1^3 + 36*d3) + (3*b + 1)*(-a*b*(3*a*b*d1^3 + d1^3 - 3*d1*d2 - 3*d1*(a*d1^2 - d2) + 6*d3) + d3)) * h3
  · intro R _ C x y
    obtain ⟨a, b, h2, h3⟩ := C
    simp only [chernChar, lineBundle, chowMul, ChowClass.mk.injEq]
    refine ⟨by ring, by ring, ?_, ?_⟩
    · linear_combination x * y * h2
    · linear_combination a * (x^2*y + x*y^2) * h3
  · intro R _ C E
    obtain ⟨a, b, h2, h3⟩ := C
    obtain ⟨rk, c1, c2, c3⟩ := E
    simp only [chernChar]
    refine ⟨fun h => ⟨h, trivial⟩, fun h h' => ⟨h, h', ?_⟩, fun h h' h'' => ⟨h, h', ?_, ?_⟩⟩
    · subst h'; linear_combination (-c2) * h2
    · subst h' h''; simp
    · subst h' h''; linear_combination (2 * a * c3) * h3 + c3 * h2
