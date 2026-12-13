import OMAStatements.S_mo_365605
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_365605.main := by
  intro X Y _ f hf
  refine ⟨fun s hs x hx y hy => hf.apply_eq_of_isPreconnected hs hx hy,
    fun x y hy => hf.apply_eq_of_isPreconnected isPreconnected_connectedComponent hy
      mem_connectedComponent, fun hne => ?_⟩
  obtain ⟨x⟩ := hne
  exact ⟨{a | f a = f x}, hf.isOpen_fiber (f x), ⟨x, rfl⟩, fun a ha b hb => ha.trans hb.symm⟩
