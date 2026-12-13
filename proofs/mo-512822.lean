-- Upstream: statements/mo-512822.lean (declaration OMA.S_mo_512822.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_512822
import Mathlib

open OMA.S_mo_512822

theorem OMA.solution : type_of% @OMA.S_mo_512822.main := by
  intro α hα hinf
  have key : ∀ X : InfSub, ∀ n : ℕ, ∃ N : ℕ, ∀ Y : ℕ → Bool, (∀ i ≤ N, Y i = X.1 i) →
      ((∃ x : Finset ℕ, IsInitSegOf x Y ∧ n ∈ α x) ↔ (∃ x : Finset ℕ, IsInitSegOf x X.1 ∧ n ∈ α x)) := by
    intro X n
    by_cases hX : ∃ x : Finset ℕ, IsInitSegOf x X.1 ∧ n ∈ α x
    · obtain ⟨x, hx, hnx⟩ := hX
      refine ⟨x.sup id, fun Y hY => ⟨fun _ => ⟨x, hx, hnx⟩, fun _ => ⟨x, ⟨fun a ha => ?_, fun a ha b hb hba => ?_⟩, hnx⟩⟩⟩
      · rw [hY a (Finset.le_sup (f := id) ha)]; exact hx.1 a ha
      · have hbN : b ≤ x.sup id := le_trans hba.le (Finset.le_sup (f := id) ha)
        exact hx.2 a ha b (by rw [← hY b hbN]; exact hb) hba
    · obtain ⟨m, hm, hnm⟩ := (hinf X).exists_gt n
      simp only [Set.mem_setOf_eq, inducedIndicator, decide_eq_true_eq] at hm
      obtain ⟨x0, hx0, hmx0⟩ := hm
      refine ⟨x0.sup id, fun Y hY => ⟨?_, fun h => absurd h hX⟩⟩
      rintro ⟨y, hy, hny⟩
      by_cases hle : ∀ a ∈ y, a ≤ x0.sup id
      · exact (hX ⟨y, ⟨fun a ha => by rw [← hY a (hle a ha)]; exact hy.1 a ha,
          fun a ha b hb hba => hy.2 a ha b (by rw [hY b (le_trans hba.le (hle a ha))]; exact hb) hba⟩, hny⟩).elim
      · push_neg at hle
        obtain ⟨a, ha, hNa⟩ := hle
        have hseg : IsInitSeg x0 y := by
          refine ⟨fun c hc => ?_, fun a' ha' b hb hba => ?_⟩
          · have hcN : c ≤ x0.sup id := Finset.le_sup (f := id) hc
            exact hy.2 a ha c (by rw [hY c hcN]; exact hx0.1 c hc) (lt_of_le_of_lt hcN hNa)
          · have hbN : b ≤ x0.sup id := le_trans hba.le (Finset.le_sup (f := id) ha')
            exact hx0.2 a' ha' b (by rw [← hY b hbN]; exact hy.1 b hb) hba
        exact (hX ⟨x0, hx0, (hα x0 y hseg).2 m hmx0 n hny hnm⟩).elim
  refine Continuous.subtype_mk (f := fun X : InfSub => inducedIndicator α X.1) ?_ _
  refine continuous_pi fun n => continuous_discrete_rng.2 fun b => ?_
  rw [isOpen_iff_forall_mem_open]
  intro X hX
  obtain ⟨N, hN⟩ := key X n
  have hopen : IsOpen {Y : ℕ → Bool | ∀ i ∈ Finset.range (N + 1), Y i = X.1 i} := by
    have := isOpen_biInter_finset (s := Finset.range (N + 1)) (f := fun i => {Y : ℕ → Bool | Y i = X.1 i})
      (fun i _ => (continuous_apply (A := fun _ : ℕ => Bool) i).isOpen_preimage ({X.1 i} : Set Bool) (isOpen_discrete _))
    convert this using 1
    ext Y
    simp
  refine ⟨Subtype.val ⁻¹' {Y : ℕ → Bool | ∀ i ∈ Finset.range (N + 1), Y i = X.1 i}, ?_,
    continuous_subtype_val.isOpen_preimage _ hopen, fun i _ => rfl⟩
  intro Y hY
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_setOf_eq, Finset.mem_range] at hY hX ⊢
  rw [← hX]
  simp only [inducedIndicator, decide_eq_decide]
  exact hN Y.1 fun i hi => hY i (by omega)
