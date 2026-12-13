import OMAStatements.S_mo_405211
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_405211.main := by
  refine ⟨fun G A _ _ f t => ?_, fun G A _ _ _ _ _ _ => ⟨fun f hf => ?_, fun c hc => ?_⟩⟩
  · simp only [OMA.S_mo_405211.d1, OMA.S_mo_405211.d2, mul_assoc]
    abel
  · show Continuous fun p : G × G => f p.2 - f (p.1 * p.2) + f p.1
    fun_prop
  · show Continuous fun t : G × G × G =>
      c (t.2.1, t.2.2) - c (t.1 * t.2.1, t.2.2) + c (t.1, t.2.1 * t.2.2) - c (t.1, t.2.1)
    fun_prop
