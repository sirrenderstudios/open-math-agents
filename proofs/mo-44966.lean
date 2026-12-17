-- Upstream: statements/mo-44966.lean (declaration OMA.S_mo_44966.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_44966
import Mathlib

open OMA.S_mo_44966

namespace OMA.S_mo_44966.Aux

theorem gp {k K : Type u} [Field k] [Field K] {n d : ℕ} (P : Presentation k n d) (f : k →+* K) :
    (P.baseChange f).groupPoints (RingHom.id K) = P.groupPoints f := by
  ext g
  simp only [Presentation.groupPoints, zeros, Presentation.baseChange, Set.mem_ofPred_eq,
    Set.forall_mem_image, MvPolynomial.eval₂_map, RingHom.id_comp]

theorem vp {k K : Type u} [Field k] [Field K] {n d : ℕ} (P : Presentation k n d) (f : k →+* K) :
    (P.baseChange f).varietyPoints (RingHom.id K) = P.varietyPoints f := by
  ext g
  simp only [Presentation.varietyPoints, zeros, Presentation.baseChange, Set.mem_ofPred_eq,
    Set.forall_mem_image, MvPolynomial.eval₂_map, RingHom.id_comp]

theorem ac {k K : Type u} [Field k] [Field K] {n d : ℕ} (P : Presentation k n d) (f : k →+* K) :
    (P.baseChange f).act (RingHom.id K) = P.act f := by
  funext g x i
  simp only [Presentation.act, Presentation.baseChange, MvPolynomial.eval₂_map, RingHom.id_comp]

end OMA.S_mo_44966.Aux

open OMA.S_mo_44966.Aux in
theorem OMA.solution : type_of% @OMA.S_mo_44966.main := by
  intro H k _ _ n d P f hA hc hr x hx hcl
  have H' := H (AlgebraicClosure k) n d (P.baseChange f)
  simp only at H'
  have e1 := gp P f
  have e2 := vp P f
  have e3 := ac P f
  have hA' : (P.baseChange f).IsAction (RingHom.id _) := by
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hA
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [e1, e2, e3] <;> assumption
  have hx' : f ∘ x ∈ (P.baseChange f).varietyPoints (RingHom.id _) := by
    rw [e2]
    intro p hp
    have h0 : MvPolynomial.eval₂ (RingHom.id k) (id x) p = 0 := hx p hp
    show MvPolynomial.eval₂ f (id (f ∘ x)) p = 0
    have := MvPolynomial.eval₂_comp_left f (RingHom.id k) (id x) p
    rw [h0, map_zero, RingHom.comp_id] at this
    exact this.symm
  have ho : (P.baseChange f).orbit (RingHom.id _) (f ∘ x) = P.orbit f (f ∘ x) := by
    simp only [Presentation.orbit, e1, e3]
  have hs : (P.baseChange f).stabilizer (RingHom.id _) (f ∘ x) = P.stabilizer f (f ∘ x) := by
    simp only [Presentation.stabilizer, e1, e3]
  rw [← hs]
  rw [← e1] at hc hr
  exact H' hA' hc hr _ hx' (ho ▸ hcl)
