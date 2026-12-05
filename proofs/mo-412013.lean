import OMAStatements.S_mo_412013

/-!
Proof. Fix the unit vector `e = single 0 1` and set `c = S (fun _ => e)`.
For `x = 0` both sides vanish (multilinearity). For `x ≠ 0` write
`x = ‖x‖ • u` with `‖u‖ = 1`. Transitivity gives `g` with `ρ g e = u`, so
invariance yields `S (fun _ => u) = c`, and multilinearity gives
`S (fun _ => ‖x‖ • u) = ‖x‖ ^ 6 * S (fun _ => u) = c * (‖x‖ ^ 2) ^ 3`.
The symmetry hypothesis is not needed.
-/

open OMA.S_mo_412013 in
theorem OMA.solution : type_of% @OMA.S_mo_412013.main := by
  intro G _ ρ htrans S _ hinv
  let e : V := EuclideanSpace.single 0 1
  have he : ‖e‖ = 1 := by simp [e]
  refine ⟨S (fun _ => e), fun x => ?_⟩
  by_cases hx : x = 0
  · subst hx
    have : S (fun _ : Fin 6 => (0 : V)) = 0 := S.map_zero
    rw [this, norm_zero]; ring
  · have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    set u : V := ‖x‖⁻¹ • x with hu
    have hu1 : ‖u‖ = 1 := by
      rw [hu, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
    have hxu : x = ‖x‖ • u := by
      rw [hu, smul_smul, mul_inv_cancel₀ hn, one_smul]
    obtain ⟨g, hg⟩ := htrans e u he hu1
    have h1 : S (fun _ => u) = S (fun _ => e) := by
      have := hinv g (fun _ => e)
      simpa [hg] using this
    have h2 : S (fun _ : Fin 6 => ‖x‖ • u) = (∏ _i : Fin 6, ‖x‖) • S (fun _ => u) :=
      S.map_smul_univ (fun _ => ‖x‖) (fun _ => u)
    calc S (fun _ => x) = S (fun _ : Fin 6 => ‖x‖ • u) := by rw [← hxu]
      _ = (∏ _i : Fin 6, ‖x‖) • S (fun _ => u) := h2
      _ = S (fun _ => e) * (‖x‖ ^ 2) ^ 3 := by
        rw [h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        ring
