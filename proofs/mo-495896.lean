import OMAStatements.S_mo_495896
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_495896.main := by
  intro A B A' B' _ _ _ _ f g α β h
  have hsq : ∀ x : A, β (f x) = g (α x) := fun x => DFunLike.congr_fun h x
  have hmem : ∀ x : f.ker, (α.comp f.ker.subtype) x ∈ g.ker := fun x => by
    rw [MonoidHom.mem_ker]
    show g (α x.1) = 1
    rw [← hsq, MonoidHom.mem_ker.1 x.2, map_one]
  let γ : f.ker →* g.ker := (α.comp f.ker.subtype).codRestrict g.ker hmem
  have hγ : ∀ x : f.ker, (γ x : A') = α x.1 := fun x => rfl
  have hinj : Function.Injective α → Function.Injective γ := fun hα x y hxy =>
    Subtype.ext (hα (by rw [← hγ x, ← hγ y, hxy]))
  have hsurj : Function.Surjective α → Function.Injective β → Function.Surjective γ := by
    intro hα hβ y
    obtain ⟨x, hx⟩ := hα y.1
    have hxk : x ∈ f.ker := by
      rw [MonoidHom.mem_ker]
      apply hβ
      rw [hsq, hx, MonoidHom.mem_ker.1 y.2, map_one]
    exact ⟨⟨x, hxk⟩, Subtype.ext hx⟩
  refine ⟨γ, ⟨hγ, hinj, hsurj, fun ha hb => ⟨hinj ha.1, hsurj ha.2 hb.1⟩⟩, ?_⟩
  rintro δ ⟨hδ, -⟩
  apply MonoidHom.ext
  intro x
  apply Subtype.ext
  rw [hδ x, hγ x]
