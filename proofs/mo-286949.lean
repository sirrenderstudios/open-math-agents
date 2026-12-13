import OMAStatements.S_mo_286949
import Mathlib

open TopologicalSpace
theorem OMA.solution : type_of% @OMA.S_mo_286949.main := by
  refine ⟨fun X _ U ι V => inf_iSup_eq U V, fun X Y _ _ f hf => ?_⟩
  refine ⟨Opens.comap ⟨f, hf⟩, map_bot _, map_top _, fun U V => map_inf _ U V, fun ι V => map_iSup _ V⟩
