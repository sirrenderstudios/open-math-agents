-- Upstream: statements/mo-394119.lean (declaration OMA.S_mo_394119.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_394119
import Mathlib

open OMA.S_mo_394119

namespace OMA.H394119

lemma ext {A : Type} [Zero A] (s t : PSections A) (h1 : s.left = t.left)
    (h2 : s.right = t.right) : s = t := by
  cases s; cases t; cases h1; cases h2; rfl

lemma pull_bij (A : Type) [Zero A] : Function.Bijective (pull (A := A)) := by
  constructor
  · intro a b h
    have := congrArg (fun s => s.left 0) h
    simpa [pull] using this
  · intro s
    refine ⟨s.left 0, ext _ _ ?_ ?_⟩
    · funext j
      simp only [pull]
      split_ifs with hj
      · rw [hj]
      · rcases lt_or_gt_of_ne hj with h | h
        · rw [s.neg j h]
        · rw [s.agree j, s.pos j h]
    · funext j
      simp only [pull]
      split_ifs with hj
      · rw [hj, s.agree]
      · rcases lt_or_gt_of_ne hj with h | h
        · rw [← s.agree j, s.neg j h]
        · rw [s.pos j h]

end OMA.H394119

theorem OMA.solution : type_of% @OMA.S_mo_394119.main := by
  refine ⟨⟨?_⟩, by norm_num, fun A _ => OMA.H394119.pull_bij A, fun A _ => ?_, ?_⟩
  · rw [isUnit_iff_ne_zero]
    simp [curve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  · exact (OMA.H394119.pull_bij _).comp (OMA.H394119.pull_bij A)
  · rintro ⟨u, v, h⟩
    have := (OMA.H394119.pull_bij _).1 ((OMA.H394119.pull_bij _).1 (h (-1)))
    have := congrArg Prod.snd this
    simp [infinityChart, finiteChart, eta] at this
