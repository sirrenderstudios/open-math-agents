-- Upstream: statements/mo-412710.lean (declaration OMA.S_mo_412710.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_412710
import Mathlib

open OMA.S_mo_412710
open scoped Matrix

theorem OMA.solution : type_of% @OMA.S_mo_412710.main := by
  intro G V _ _ _ n b ρ
  have hmul : ∀ (g : G) (x : V), actionMatrix b ρ g *ᵥ b.equivFun x = b.equivFun (ρ g x) := by
    intro g x
    have hx : x = ∑ j, b.equivFun x j • b j := by
      conv_lhs => rw [← b.sum_repr x]
      simp [Module.Basis.equivFun_apply]
    have key : ρ g x = ∑ j, b.equivFun x j • ρ g (b j) := by
      conv_lhs => rw [hx]
      rw [map_sum]
      simp [map_smul]
    funext i
    simp only [Matrix.mulVec, dotProduct, actionMatrix]
    rw [key]
    simp [Module.Basis.equivFun_apply, map_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hfin : (Set.range (actionMatrix b ρ)).Finite := Set.toFinite _
  refine ⟨⟨hfin.toFinset, fun A => by simp⟩, ?_⟩
  intro table htable
  have horbit : ∀ x y : V, b.equivFun y ∈ orbitFromTable table (b.equivFun x) ↔
      ∃ g : G, ρ g x = y := by
    intro x y
    simp only [orbitFromTable, Finset.mem_insert, Finset.mem_image]
    constructor
    · rintro (h | ⟨A, hA, hAy⟩)
      · exact ⟨1, b.equivFun.injective (by simpa using h.symm)⟩
      · obtain ⟨g, hg⟩ := (htable A).1 hA
        exact ⟨g, b.equivFun.injective (by rw [← hmul, hg, hAy])⟩
    · rintro ⟨g, hg⟩
      by_cases h : b.equivFun y = b.equivFun x
      · exact Or.inl h
      · right
        exact ⟨actionMatrix b ρ g, (htable _).2 ⟨g, rfl⟩, by rw [hmul, hg]⟩
  have hact : ∀ (g h : G) (x : V), ρ (g * h) x = ρ g (ρ h x) := by
    intro g h x; simp [map_mul, Module.End.mul_apply]
  have hinv : ∀ (g : G) (x : V), ρ g⁻¹ (ρ g x) = x := by
    intro g x; rw [← hact]; simp
  have hset : ∀ (x : V) (g : G),
      orbitFromTable table (b.equivFun x) = orbitFromTable table (b.equivFun (ρ g x)) := by
    intro x g
    ext z
    obtain ⟨y, rfl⟩ := b.equivFun.surjective z
    rw [horbit, horbit]
    constructor
    · rintro ⟨h, hh⟩
      exact ⟨h * g⁻¹, by rw [hact, hinv, hh]⟩
    · rintro ⟨h, hh⟩
      exact ⟨h * g, by rw [hact, hh]⟩
  letI := coordinateOrder n
  have hrep : ∀ u v : Coordinates n, orbitFromTable table u = orbitFromTable table v →
      representative table u = representative table v := by
    intro u v huv
    simp only [representative]
    congr 1
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    obtain ⟨y', rfl⟩ := b.equivFun.surjective y
    rw [horbit]
    exact exists_congr fun g => b.equivFun.injective.eq_iff.symm
  · intro x
    have hmem : representative table (b.equivFun x) ∈ orbitFromTable table (b.equivFun x) :=
      Finset.min'_mem _ _
    obtain ⟨y, hy⟩ := b.equivFun.surjective (representative table (b.equivFun x))
    rw [← hy] at hmem
    obtain ⟨g, hg⟩ := (horbit x y).1 hmem
    exact ⟨g, by rw [hg, hy]⟩
  · intro x y
    constructor
    · intro hr
      have hmx : representative table (b.equivFun x) ∈ orbitFromTable table (b.equivFun x) :=
        Finset.min'_mem _ _
      have hmy : representative table (b.equivFun y) ∈ orbitFromTable table (b.equivFun y) :=
        Finset.min'_mem _ _
      obtain ⟨u, hu⟩ := b.equivFun.surjective (representative table (b.equivFun x))
      obtain ⟨v, hv⟩ := b.equivFun.surjective (representative table (b.equivFun y))
      rw [← hu] at hmx
      rw [← hv] at hmy
      obtain ⟨g, hg⟩ := (horbit x u).1 hmx
      obtain ⟨h, hh⟩ := (horbit y v).1 hmy
      refine ⟨h⁻¹ * g, ?_⟩
      have huv : u = v := by
        apply b.equivFun.injective
        rw [hu, hv, hr]
      rw [hact, hg, huv, ← hh, hinv]
    · rintro ⟨g, hg⟩
      rw [← hg]
      exact hrep _ _ (hset x g)
