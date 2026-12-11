-- Upstream: statements/mo-50421.lean (declaration OMA.S_mo_50421.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_50421
import Mathlib

open OMA.S_mo_50421

theorem OMA.solution : type_of% @OMA.S_mo_50421.main := by
  intro sat
  by_contra h
  push_neg at h
  choose f hf using h
  have hinj : Function.Injective f := by
    intro a b hab
    have hb := (hf b).1
    rw [← hab] at hb
    exact ((hf a).2 b hb).symm
  have hc : Countable ConvergentSeries := hinj.countable
  let g : ℝ → ConvergentSeries := fun c => ⟨fun n => if n = 0 then c else 0, 1, one_pos, by
    have e : (fun n : ℕ => |(if n = 0 then c else 0)| * (1 : ℝ) ^ n) =
        fun n => if n = 0 then |c| else 0 := by
      funext n
      split_ifs <;> simp
    rw [e]
    exact (hasSum_ite_eq 0 |c|).summable⟩
  have hg : Function.Injective g := by
    intro c d hcd
    have := congrArg (fun a : ConvergentSeries => a.1 0) hcd
    simpa [g] using this
  have : Countable ℝ := hg.countable
  exact Cardinal.not_countable_real (Set.countable_univ)
