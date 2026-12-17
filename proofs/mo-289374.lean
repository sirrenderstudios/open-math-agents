-- Upstream: statements/mo-289374.lean (declaration OMA.S_mo_289374.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_289374
import Mathlib

open OMA.S_mo_289374

theorem OMA.solution : type_of% @OMA.S_mo_289374.main := by
  intro X Y _ m r C
  let ρ : X → ℕ := fun x => letI := C.field x; (C.A x).rank
  have hst : ∀ x, stabilizer C x = r - ρ x := fun x => rfl
  have rk_le : ∀ x, ρ x ≤ r := fun x => by
    letI := C.field x
    exact Matrix.rank_le_width _
  have rkT : ∀ x, (letI := C.field x; (C.A x).transpose.rank) = ρ x := fun x => by
    letI := C.field x
    exact Matrix.rank_transpose _
  have hmono : ∀ y z : Y, y ∈ closure ({z} : Set Y) → ρ (C.π y) ≤ ρ (C.π z) := C.rankMono
  have hfb : ∀ y, C.dim y + ρ (C.π y) ≤ C.baseDim (C.π y) + m := by
    intro y
    have h := C.fiberBound y
    rw [rkT] at h
    exact h
  have hfg : ∀ x, ∃ y, C.π y = x ∧ C.dim y + ρ x = C.baseDim x + m := by
    intro x
    obtain ⟨y, hy, h⟩ := C.fiberGeneric x
    rw [rkT] at h
    exact ⟨y, hy, h⟩
  constructor
  · intro hvg
    have hgen : ∀ z ∈ C.generic, ρ (C.π z) = r := by
      intro z hz
      by_contra hne
      have hlt := lt_of_le_of_ne (rk_le (C.π z)) hne
      have h1 := hvg (r - ρ (C.π z)) (by omega) (C.π z) (hst _)
      have h2 := C.height z hz
      have h3 := hfb z
      have h4 := C.baseLe (C.π z)
      omega
    rw [dense_iff_closure_eq, Set.eq_univ_iff_forall]
    intro y
    obtain ⟨z, hz, hyz⟩ := C.cover y
    have hzS : z ∈ {y : Y | stabilizer C (C.π y) = 0} := by
      show stabilizer C (C.π z) = 0
      rw [hst, hgen z hz]; simp
    exact closure_mono (Set.singleton_subset_iff.mpr hzS) hyz
  · intro hd n hn x hx
    rw [hst] at hx
    obtain ⟨y, rfl, hy⟩ := hfg x
    let Z := {z ∈ C.generic | ρ (C.π z) = r}
    have hZ : Z.Finite := C.finite.subset (fun z hz => hz.1)
    have hcl : IsClosed (⋃ z ∈ Z, closure ({z} : Set Y)) :=
      hZ.isClosed_biUnion (fun _ _ => isClosed_closure)
    have hsub : {y : Y | stabilizer C (C.π y) = 0} ⊆ ⋃ z ∈ Z, closure ({z} : Set Y) := by
      intro s hs
      have hs' : stabilizer C (C.π s) = 0 := hs
      rw [hst] at hs'
      obtain ⟨z, hz, hsz⟩ := C.cover s
      have := hmono s z hsz
      have := rk_le (C.π z)
      have := rk_le (C.π s)
      exact Set.mem_biUnion (x := z) ⟨hz, by omega⟩ hsz
    have hy_mem : y ∈ ⋃ z ∈ Z, closure ({z} : Set Y) := by
      have := closure_minimal hsub hcl
      rw [hd.closure_eq] at this
      exact this (Set.mem_univ y)
    obtain ⟨z, ⟨hzg, hzr⟩, hyz⟩ := Set.mem_iUnion₂.mp hy_mem
    have hne : y ≠ z := by
      rintro rfl
      omega
    have hdrop := C.drop y z hyz hne
    have h1 := hfb z
    have h2 := C.baseLe (C.π z)
    have h3 := rk_le (C.π y)
    omega
