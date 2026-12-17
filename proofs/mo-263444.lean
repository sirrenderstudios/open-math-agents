-- Upstream: statements/mo-263444.lean (declaration OMA.S_mo_263444.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_263444
import Mathlib

open OMA.S_mo_263444

theorem OMA.solution : type_of% @OMA.S_mo_263444.main := by
  intro p hp K _ _ V q hq hker hsurj ⟨f, hfs, hf⟩
  have hpos : 0 < p - 1 := by omega
  let i0 : Fin (p - 1) := ⟨0, hpos⟩
  let g : (Fin (p - 1) → K) →ₗ[K] (Fin (p - 1) → K) :=
    { toFun := fun v => q (f v i0)
      map_add' := fun x y => by rw [map_add]; exact map_add q (f x i0) (f y i0)
      map_smul' := fun a v => by
        simp only [RingHom.id_apply]
        rw [hf a v, Pi.smul_apply, smul_eq_mul, hq] }
  have gs : Function.Surjective g := by
    intro w
    obtain ⟨x, rfl⟩ := hsurj w
    obtain ⟨v, hv⟩ := hfs (fun _ => x)
    exact ⟨v, by simp [g, hv]⟩
  have gi : Function.Injective g := LinearMap.injective_iff_surjective.mpr gs
  obtain ⟨v, hv⟩ := hfs (fun _ => 1)
  have h1 : g v = g 0 := by
    have : q 1 = 0 := (hker 1).mpr ⟨1, one_pow p⟩
    show q (f v i0) = q (f 0 i0)
    rw [hv, map_zero]
    exact this.trans (map_zero q).symm
  have := gi h1
  subst this
  have h0 : f 0 = 0 := map_zero f
  have := congrFun hv i0
  rw [h0] at this
  exact zero_ne_one (α := K) this
