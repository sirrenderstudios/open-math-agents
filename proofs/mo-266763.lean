import OMAStatements.S_mo_266763

/-!
Proof. If `finrank k V = 0` then `V` is a subsingleton. Every chart of `B` is injective on its
source and lands in `V`, so the source of the chart at `x` is exactly `{x}`; hence singletons are
open and `B` is discrete. On a discrete manifold modelled on a point, every map `B → Grass k n`
is smooth in the coordinates `e`: continuity is automatic, and the coordinate representative is a
function out of the subsingleton `V`, hence constant and smooth. So `Subtype.val` is injective
(always) and surjective (every function is smooth), i.e. a bijection.
-/

namespace OMA.S_mo_266763

theorem smooth_on_point {k : Type*} [RCLike k] {V : Type*} [NormedAddCommGroup V]
    [NormedSpace k V] [Subsingleton V] {E : Type*} [NormedAddCommGroup E] [NormedSpace k E]
    (m : WithTop ℕ∞) (g : V → E) (s : Set V) (y : V) : ContDiffWithinAt k m g s y := by
  have hg : g = fun _ => g 0 := funext fun z => congrArg g (Subsingleton.elim z 0)
  rw [hg]
  exact contDiffWithinAt_const

end OMA.S_mo_266763

open OMA.S_mo_266763 in
theorem OMA.solution : type_of% @OMA.S_mo_266763.main := by
  intro k _ V _ _ _ hV B _ _ _ n E _ _ e
  have : Subsingleton V := Module.finrank_zero_iff.mp hV
  have hd : DiscreteTopology B := by
    rw [discreteTopology_iff_isOpen_singleton]
    intro x
    have hsrc : (chartAt V x).source = {x} := by
      ext y
      constructor
      · intro hy
        exact (chartAt V x).injOn hy (mem_chart_source V x) (Subsingleton.elim _ _)
      · intro hy
        rw [Set.mem_singleton_iff] at hy
        rw [hy]
        exact mem_chart_source V x
    rw [← hsrc]
    exact (chartAt V x).open_source
  refine ⟨hd, Subtype.val_injective, fun f => ⟨⟨f, ?_⟩, rfl⟩⟩
  intro x
  rw [contMDiffAt_iff]
  exact ⟨continuous_of_discreteTopology.continuousAt, smooth_on_point _ _ _ _⟩
