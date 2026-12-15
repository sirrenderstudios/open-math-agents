import OMAStatements.S_mo_471046
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_471046.main := by
  intro α _ _ _ hcov f
  have ms : ∀ x, f (Order.succ x) = Order.succ (f x) := fun x => by
    simpa using (f.toInitialSeg).map_succ x
  have mp : ∀ l, Order.IsSuccPrelimit l → Order.IsSuccPrelimit (f l) := fun l h => by
    simpa using (f.toInitialSeg).map_isSuccPrelimit h
  have it : ∀ n l, f (Order.succ^[n] l) = Order.succ^[n] (f l) := by
    intro n
    induction n with
    | zero => intro l; simp
    | succ n ih =>
      intro l
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ms, ih]
  refine ⟨fun l n hl => ⟨f l, mp l hl, it n l⟩, fun x hx => ?_⟩
  obtain ⟨l, n, hl, rfl⟩ := hcov x
  rw [it, ← Function.iterate_succ_apply' Order.succ n l, Function.iterate_succ_apply] at hx
  have h2 : f l = Order.succ l := (Order.succ_injective.iterate n) hx
  exact Order.not_isSuccPrelimit_succ l (h2 ▸ mp l hl)
