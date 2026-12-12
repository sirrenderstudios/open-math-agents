-- Upstream: statements/mo-390468.lean (declaration OMA.S_mo_390468.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_390468
import Mathlib

open OMA.S_mo_390468

theorem OMA.solution : type_of% @OMA.S_mo_390468.main := by
  intro G H _ _ Z₁ Z₂ hZ₁ hZ₂ θ N iG iH
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨z, rfl⟩ : ∃ z : Z₁, p = (z.1, (θ z).1⁻¹) := hp
    rw [Subgroup.mem_center_iff]
    intro q
    ext
    · simp only [Prod.fst_mul]
      exact Subgroup.mem_center_iff.mp (hZ₁ z.2) q.1
    · simp only [Prod.snd_mul]
      exact Subgroup.mem_center_iff.mp ((Subgroup.center H).inv_mem (hZ₂ (θ z).2)) q.2
  · rw [injective_iff_map_eq_one]
    intro g hg
    have hm : ((g, 1) : G × H) ∈ N := (QuotientGroup.eq_one_iff ((g, 1) : G × H)).mp hg
    obtain ⟨z, hz⟩ : ∃ z : Z₁, ((g, 1) : G × H) = (z.1, (θ z).1⁻¹) := hm
    have h2 : (1 : H) = (θ z).1⁻¹ := congrArg Prod.snd hz
    have h1 : (θ z).1 = 1 := inv_eq_one.mp h2.symm
    have h3 : z = 1 := θ.injective (Subtype.ext (by rw [h1, map_one]; rfl))
    have h4 : g = z.1 := congrArg Prod.fst hz
    rw [h4, h3]
    rfl
  · rw [injective_iff_map_eq_one]
    intro h hh
    have hm : ((1, h) : G × H) ∈ N := (QuotientGroup.eq_one_iff ((1, h) : G × H)).mp hh
    obtain ⟨z, hz⟩ : ∃ z : Z₁, ((1, h) : G × H) = (z.1, (θ z).1⁻¹) := hm
    have h1 : z = 1 := Subtype.ext (congrArg Prod.fst hz).symm
    have h2 : h = (θ z).1⁻¹ := congrArg Prod.snd hz
    rw [h2, h1, map_one]
    simp
  · intro g h
    show QuotientGroup.mk' N (g, 1) * QuotientGroup.mk' N (1, h) = QuotientGroup.mk' N (1, h) * QuotientGroup.mk' N (g, 1)
    rw [← map_mul, ← map_mul]
    congr 1
    ext <;> simp
