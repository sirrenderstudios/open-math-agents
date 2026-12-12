-- Upstream: statements/mo-289577.lean (declaration OMA.S_mo_289577.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_289577
import Mathlib

open OMA.S_mo_289577

theorem OMA.solution : type_of% @OMA.S_mo_289577.main := by
  intro I c cLift rLift hc hL hr
  choose m hm using hr
  have he : ∀ i j k, ∃ e : ℤ, cLift i j k = ((c i j k).val : ℤ) + 2 * e := by
    intro i j k
    have h0 : ((cLift i j k - ((c i j k).val : ℤ) : ℤ) : ZMod 2) = 0 := by
      push_cast
      rw [hL, ZMod.natCast_zmod_val, sub_self]
    obtain ⟨e, he⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h0
    exact ⟨e, by omega⟩
  choose e he using he
  have hw : ∀ i j k l, ∃ w : ℤ,
      cech2 (fun i j k => ((c i j k).val : ℤ)) i j k l = 2 * w := by
    intro i j k l
    have h0 : ((cech2 (fun i j k => ((c i j k).val : ℤ)) i j k l : ℤ) : ZMod 2) = 0 := by
      have := hc i j k l
      simp only [cech2] at this ⊢
      push_cast
      simp only [ZMod.natCast_zmod_val]
      exact this
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h0
  choose w hw using hw
  simp only [cech2] at hw
  have hβ : ∀ i j k l : I, 2 * (w i j k l + cech2 e i j k l) = cech2 cLift i j k l := by
    intro i j k l
    simp only [cech2, he]
    linarith [hw i j k l]
  refine ⟨fun i j k l => w i j k l + cech2 e i j k l,
    fun i j k l => w i j k l + cech2 m i j k l, hβ, ?_, ?_, ?_,
    fun i j k => m i j k - e i j k, ?_⟩
  · intro a b c' d' f
    simp only [cech3, cech2] at hβ ⊢
    linarith [hβ b c' d' f, hβ a c' d' f, hβ a b d' f, hβ a b c' f, hβ a b c' d']
  · intro i j k l
    have hm' : ∀ i j k, rLift i j k = ((ZMod.val (c i j k) : ℕ) : ℝ) / 2 + m i j k := by
      intro i j k
      have h' : ((ZMod.val (c i j k) : ℕ) : ℝ) = ((Fin.val (c i j k : Fin 2) : ℕ) : ℝ) := rfl
      linarith [hm i j k]
    have := congrArg (fun z : ℤ => (z : ℝ)) (hw i j k l)
    simp only [cech2, hm']
    push_cast at this ⊢
    linarith
  · intro a b c' d' f
    simp only [cech3, cech2]
    linarith [hw b c' d' f, hw a c' d' f, hw a b d' f, hw a b c' f, hw a b c' d']
  · intro i j k l
    simp only [cech2]
    ring
