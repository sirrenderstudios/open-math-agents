-- Upstream: statements/mo-462371.lean (declaration OMA.S_mo_462371.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_462371
import Mathlib

open OMA.S_mo_462371

theorem OMA.solution : type_of% @OMA.S_mo_462371.main := by
  intro R M N _ _ _ _ _ π hπ
  refine ⟨{ toFun := fun S => ⟨S.comap π, fun v hv => by simp [LinearMap.mem_ker.mp hv]⟩
            invFun := fun L => L.1.map π
            left_inv := fun S => Submodule.map_comap_eq_of_surjective hπ S
            right_inv := fun L => Subtype.ext (by
              show Submodule.comap π (Submodule.map π L.1) = L.1
              rw [Submodule.comap_map_eq, sup_eq_left.mpr L.2])
            map_rel_iff' := ?_ }, fun S => rfl, fun L => rfl⟩
  intro S T
  constructor
  · intro h
    rw [← Submodule.map_comap_eq_of_surjective hπ S, ← Submodule.map_comap_eq_of_surjective hπ T]
    exact Submodule.map_mono h
  · intro h
    exact Submodule.comap_mono h
