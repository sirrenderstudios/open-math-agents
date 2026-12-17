-- Upstream: statements/mo-332691.lean (declaration OMA.S_mo_332691.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_332691
import Mathlib

open OMA.S_mo_332691
open scoped unitInterval

theorem OMA.solution : type_of% @OMA.S_mo_332691.main := by
  intro k X _ _ x _ ⟨mX, mI, e, hu, hz, hnat⟩
  classical
  have hcI : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  obtain ⟨c, hc⟩ := exists_ne (Path.Homotopic.Quotient.refl x)
  induction c using Quotient.ind with
  | _ p =>
  let f : H0 k x x := fun c => if c = Path.Homotopic.Quotient.refl x then 1 else 0
  have h1 := hnat p f e
  rw [hu] at h1
  let γ : Path (0 : I) 1 := ⟨ContinuousMap.id I, rfl, rfl⟩
  have key1 : pull p p.source.symm p.target.symm f = 0 := by
    funext q
    rw [Subsingleton.elim q (Path.Homotopic.Quotient.mk γ)]
    show f (((Path.Homotopic.Quotient.mk γ).map p.toContinuousMap).cast _ _) = 0
    rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
    have hp : (γ.map p.toContinuousMap.continuous).cast p.source.symm p.target.symm = p := by
      ext t; rfl
    rw [hp]
    simp only [f]
    exact if_neg hc
  rw [key1, hz] at h1
  have h2 := congrFun h1 (Path.Homotopic.Quotient.refl (0 : I))
  have h3 : pull p p.source.symm p.source.symm f (Path.Homotopic.Quotient.refl (0 : I)) = 1 := by
    show f (((Path.Homotopic.Quotient.mk (Path.refl (0 : I))).map p.toContinuousMap).cast _ _) = 1
    rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
    have hp : ((Path.refl (0 : I)).map p.toContinuousMap.continuous).cast p.source.symm
        p.source.symm = Path.refl x := by
      ext t; exact p.source
    rw [hp]
    simp [f]
  rw [h3] at h2
  exact one_ne_zero h2
