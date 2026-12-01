import Mathlib

/-!
# Hartsfield–Ringel antimagic graph conjecture

Source: N. Hartsfield and G. Ringel, *Pearls in Graph Theory*, Academic Press 1990 (catalogue
entry `hartsfield-ringel-antimagic-conjecture`; see also Alon, Kaplan, Lev, Roditty and Yuster,
*Dense graphs are antimagic*, J. Graph Theory 47 (2004)).
Credit: @sirrenderstudios

A graph with `m` edges is *antimagic* if its edges can be labelled bijectively with `1, …, m` so
that the vertex sums (the sum of the labels of the edges incident to a vertex) are pairwise
distinct.

Conjecture (Hartsfield and Ringel): every connected graph other than `K₂` is antimagic.

Conventions:
* A finite simple graph on `n` vertices is `G : SimpleGraph (Fin n)`.
* A labelling is a function `f : Sym2 (Fin n) → ℕ` whose restriction to the edge set is a
  bijection onto `{1, …, m}`, where `m = G.edgeFinset.card` is the number of edges
  (`Set.BijOn f G.edgeSet (Set.Icc 1 m)`); values off the edge set are irrelevant.
* The vertex sum at `v` is `∑ e ∈ G.incidenceFinset v, f e`, the sum over the edges incident
  to `v`; antimagic means `v ↦` (vertex sum at `v`) is injective.
* A connected graph is nonempty; the only connected graph on two vertices is `K₂`, so "other than
  `K₂`" is the hypothesis `n ≠ 2`. (The one-vertex graph is antimagic vacuously.)
-/

namespace OMA.S_hartsfield_ringel_antimagic_conjecture

open Classical in
/-- `G` is antimagic: some bijective labelling of its edges by `1, …, m` gives pairwise distinct
vertex sums. -/
def IsAntimagic {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ f : Sym2 (Fin n) → ℕ,
    Set.BijOn f G.edgeSet (Set.Icc 1 G.edgeFinset.card) ∧
      Function.Injective fun v => ∑ e ∈ G.incidenceFinset v, f e

/-- Hartsfield–Ringel conjecture: every connected graph other than `K₂` is antimagic. -/
theorem main : ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.Connected → n ≠ 2 → IsAntimagic G := by
  sorry

end OMA.S_hartsfield_ringel_antimagic_conjecture
