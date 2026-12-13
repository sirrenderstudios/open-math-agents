import OMAStatements.S_mo_456677
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_456677.main := by
  intro G _ _
  obtain ⟨ι, _, p, hp, e, ⟨f⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite G
  let eqv : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  refine ⟨Fintype.card ι, fun j => p (eqv.symm j) ^ e (eqv.symm j), fun j => pow_pos (hp _).pos _, ⟨?_⟩⟩
  exact (f.trans (DirectSum.addEquivProd _)).trans
    (RingEquiv.piCongrLeft' (fun i => ZMod (p i ^ e i)) eqv).toAddEquiv
