-- Upstream: statements/mo-331197.lean (declaration OMA.S_mo_331197.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_331197
import Mathlib

open OMA.S_mo_331197

theorem OMA.solution : type_of% @OMA.S_mo_331197.main := by
  classical
  have key : ∀ (A B X Y : Type) (i : A → B) (p : X → Y), Function.Injective i → Function.Surjective p → HasLLP i p := by
    intro A B X Y i p hi hp u v h
    refine ⟨fun b => if hb : ∃ a, i a = b then u hb.choose else (hp (v b)).choose, ?_, ?_⟩
    · funext a
      have hb : ∃ a', i a' = i a := ⟨a, rfl⟩
      simp only [Function.comp_apply, dif_pos hb]
      exact congrArg u (hi hb.choose_spec)
    · funext b
      simp only [Function.comp_apply]
      split_ifs with hb
      · exact (congrFun h hb.choose).trans (congrArg v hb.choose_spec)
      · exact (hp (v b)).choose_spec
  refine ⟨fun A B i => ⟨fun hi X Y p hp => key A B X Y i p hi hp, fun H => ?_⟩,
    fun X Y p => ⟨fun hp A B i hi => key A B X Y i p hi hp, fun H => ?_⟩,
    fun X Y f => ⟨X ⊕ Y, Sum.inl, Sum.elim f id, Sum.inl_injective, fun y => ⟨Sum.inr y, rfl⟩, rfl⟩⟩
  · intro a1 a2 he
    obtain ⟨l, hl, -⟩ := H A PUnit (fun _ => PUnit.unit) (fun _ => ⟨a1, rfl⟩) id (fun _ => PUnit.unit) rfl
    have h1 : l (i a1) = a1 := congrFun hl a1
    have h2 : l (i a2) = a2 := congrFun hl a2
    calc a1 = l (i a1) := h1.symm
      _ = l (i a2) := by rw [he]
      _ = a2 := h2
  · obtain ⟨l, -, hl⟩ := H Empty Y Empty.elim (fun a _ _ => Empty.elim a) Empty.elim id (funext fun a => Empty.elim a)
    exact fun y => ⟨l y, congrFun hl y⟩
