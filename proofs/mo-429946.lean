-- Upstream: statements/mo-429946.lean (declaration OMA.S_mo_429946.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_429946
import Mathlib

open OMA.S_mo_429946

theorem OMA.solution : type_of% @OMA.S_mo_429946.main := by
  constructor
  · intro R σ _ B _ _ I _ φ
    choose g hg using fun i => Ideal.Quotient.mk_surjective (φ (MvPolynomial.X i))
    refine ⟨MvPolynomial.aeval g, MvPolynomial.algHom_ext fun i => ?_⟩
    rw [AlgHom.comp_apply, MvPolynomial.aeval_X]
    exact hg i
  · intro R A B _ _ _ _ _ _ _ hA hB C _ _ I hI φ
    obtain ⟨f, hf⟩ := hA C I hI (φ.comp (IsScalarTower.toAlgHom R A B))
    letI : Algebra A C := f.toRingHom.toAlgebra
    haveI : IsScalarTower R A C := IsScalarTower.of_algebraMap_eq fun r => (f.commutes r).symm
    let φ' : B →ₐ[A] C ⧸ I :=
      { φ.toRingHom with commutes' := fun a => (DFunLike.congr_fun hf a).symm }
    obtain ⟨g, hg⟩ := hB C I hI φ'
    refine ⟨g.restrictScalars R, ?_⟩
    ext b
    exact DFunLike.congr_fun hg b
