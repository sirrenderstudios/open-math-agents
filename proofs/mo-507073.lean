import OMAStatements.S_mo_507073
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_507073.main := by
  intro G _ H
  have hc : H.normalCore.Normal ∧ H.normalCore ≤ H ∧
      ∀ N : Subgroup G, N.Normal → N ≤ H → N ≤ H.normalCore :=
    ⟨inferInstance, Subgroup.normalCore_le H, fun N hN h => by
      haveI := hN; exact Subgroup.normal_le_normalCore.2 h⟩
  refine ⟨⟨H.normalCore, hc, ?_⟩, hc⟩
  rintro L ⟨hLn, hLH, hLmax⟩
  exact le_antisymm (hc.2.2 L hLn hLH) (hLmax _ hc.1 hc.2.1)
