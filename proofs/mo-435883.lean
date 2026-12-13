-- Upstream: statements/mo-435883.lean (declaration OMA.S_mo_435883.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_435883
import Mathlib

open OMA.S_mo_435883

theorem OMA.solution : type_of% @OMA.S_mo_435883.main := by
  refine ⟨fun n φ u x j hφ hu => ?_, fun H _ _ U M G hc => ?_⟩
  · refine ⟨by
      rw [norm_mul, show -Complex.I * (φ x : ℂ) = ((-(φ x) : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul], ?_⟩
    have hφc := (hφ.hasDerivAt.ofReal_comp.const_mul Complex.I).cexp.mul hu.hasDerivAt
    have hd : deriv (fun t => Complex.exp (Complex.I * (φ (Function.update x j t) : ℂ)) *
        u (Function.update x j t)) (x j) = _ := hφc.deriv
    have hdφ := hφ.hasDerivAt.ofReal_comp.deriv
    rw [hd]
    simp only [Function.update_eq_self]
    have hE : Complex.exp (-Complex.I * (φ x : ℂ)) * Complex.exp (Complex.I * (φ x : ℂ)) = 1 := by
      rw [← Complex.exp_add]; simp
    linear_combination ((deriv (fun t => φ (Function.update x j t)) (x j) : ℂ) * u x -
        Complex.I * deriv (fun t => u (Function.update x j t)) (x j)) * hE +
      (-(Complex.exp (-Complex.I * (φ x : ℂ)) * Complex.exp (Complex.I * (φ x : ℂ))) *
        (deriv (fun t => φ (Function.update x j t)) (x j) : ℂ) * u x) * Complex.I_sq +
      (Complex.exp (-Complex.I * (φ x : ℂ)) * Complex.exp (Complex.I * (φ x : ℂ)) *
        Complex.I ^ 2) * u x * hdφ
  · have key : M.comp (U.toLinearIsometry.toContinuousLinearMap.comp
        (G.comp U.symm.toLinearIsometry.toContinuousLinearMap)) =
        U.toLinearIsometry.toContinuousLinearMap.comp
          ((M.comp G).comp U.symm.toLinearIsometry.toContinuousLinearMap) := by
      ext w
      simpa using congrArg (fun T => T (G (U.symm w))) hc
    rw [key]
    refine ⟨?_, fun w => by simp⟩
    have hU : U.symm.toLinearIsometry.toContinuousLinearMap =
        ((U.symm : H ≃L[ℂ] H) : H →L[ℂ] H) := by ext; rfl
    rw [LinearIsometry.norm_toContinuousLinearMap_comp, hU,
      ContinuousLinearMap.opNorm_comp_linearIsometryEquiv]
