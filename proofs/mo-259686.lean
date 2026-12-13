import OMAStatements.S_mo_259686
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_259686.main := by
  intro X
  constructor
  · intro h
    have hne : Nonempty X := by
      by_contra hX
      rw [not_nonempty_iff] at hX
      obtain ⟨p, -⟩ := (h Empty (fun _ => Empty)).2 (fun x => (hX.false x).elim)
      exact p.1.elim
    refine ⟨hne, ⟨fun a b => ?_⟩⟩
    obtain ⟨p, hp⟩ := (h X (fun _ => Unit)).2 (fun x => ⟨x, ()⟩)
    have ha := congrArg Sigma.fst (congrFun hp a)
    have hb := congrArg Sigma.fst (congrFun hp b)
    exact ha.symm.trans hb
  · rintro ⟨⟨x₀⟩, hs⟩ ι Y
    have hx : ∀ x : X, x = x₀ := fun x => Subsingleton.elim x x₀
    constructor
    · rintro ⟨i, g⟩ ⟨j, g'⟩ hpq
      have h0 := congrFun hpq x₀
      simp only [Sigma.mk.injEq] at h0
      obtain ⟨hij, hg⟩ := h0
      subst hij
      have hg' : g = g' := by
        funext x
        rw [hx x]
        exact eq_of_heq hg
      rw [hg']
    · intro q
      refine ⟨⟨(q x₀).1, fun _ => (q x₀).2⟩, ?_⟩
      funext x
      rw [hx x]
