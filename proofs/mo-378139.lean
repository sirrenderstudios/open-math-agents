-- Upstream: statements/mo-378139.lean (declaration OMA.S_mo_378139.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_378139
import Mathlib

open OMA.S_mo_378139

theorem OMA.solution : type_of% @OMA.S_mo_378139.main := by
  intro A hA hAA
  have hne : ∀ n, (A n \ ⋃ m ∈ Set.Iio n, A m).Nonempty := fun n => by
    have : (A n ∩ ⋃ m ∈ Set.Iio n, A m).Finite := by
      rw [Set.inter_iUnion₂]
      exact Set.Finite.biUnion (Set.finite_Iio n) fun m hm => hAA n m (Set.mem_Iio.1 hm).ne'
    have h2 := (hA n).diff this
    rw [Set.diff_self_inter] at h2
    exact h2.nonempty
  choose f hf using hne
  refine ⟨(Set.range f)ᶜ, fun n => ?_, fun n h => h (hf n).1 ⟨n, rfl⟩⟩
  have hfin : (f '' Set.Iic n).Finite := (Set.finite_Iic n).image f
  refine ((hA n).diff hfin).mono ?_
  rintro x ⟨hx, hx2⟩
  refine ⟨hx, ?_⟩
  rintro ⟨m, rfl⟩
  apply hx2
  refine ⟨m, ?_, rfl⟩
  by_contra hmn
  simp only [Set.mem_Iic, not_le] at hmn
  exact (hf m).2 (Set.mem_iUnion₂.2 ⟨n, hmn, hx⟩)
