import OMAStatements.S_mo_261948

theorem OMA.solution : type_of% @OMA.S_mo_261948.main := by
  intro A _ hps
  have hA : IsNoetherianRing A :=
    isNoetherianRing_of_surjective (PowerSeries A) A
      (PowerSeries.constantCoeff (R := A))
      (fun a => ⟨PowerSeries.C a, PowerSeries.constantCoeff_C a⟩)
  exact Polynomial.isNoetherianRing
