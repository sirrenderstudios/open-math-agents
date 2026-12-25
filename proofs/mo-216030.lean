import OMAStatements.S_mo_216030

theorem OMA.solution : type_of% @OMA.S_mo_216030.main := by
  intro α N _
  set S := OMA.S_mo_216030.smallResidueUnits α N
  constructor
  · let e1 : {ab : (ZMod α)ˣ × (ZMod α)ˣ // (ab.1 * ab.2)⁻¹ ∈ S} ≃ (ZMod α)ˣ × {s : (ZMod α)ˣ // s ∈ S} :=
      { toFun := fun x => (x.1.1, ⟨(x.1.1 * x.1.2)⁻¹, x.2⟩)
        invFun := fun y => ⟨(y.1, y.1⁻¹ * y.2.1⁻¹), by
          have : (y.1 * (y.1⁻¹ * y.2.1⁻¹))⁻¹ = y.2.1 := by group
          rw [this]; exact y.2.2⟩
        left_inv := fun x => by
          ext <;> simp [mul_inv_rev, mul_assoc]
        right_inv := fun y => by
          ext <;> simp [mul_inv_rev, mul_assoc] }
    rw [Fintype.card_congr e1, Fintype.card_prod, Fintype.card_coe]
  · let e2 : {ab : (ZMod α)ˣ × (ZMod α)ˣ // ab.1⁻¹ * ab.2 ∈ S} ≃ (ZMod α)ˣ × {s : (ZMod α)ˣ // s ∈ S} :=
      { toFun := fun x => (x.1.1, ⟨x.1.1⁻¹ * x.1.2, x.2⟩)
        invFun := fun y => ⟨(y.1, y.1 * y.2.1), by
          have : y.1⁻¹ * (y.1 * y.2.1) = y.2.1 := by group
          rw [this]; exact y.2.2⟩
        left_inv := fun x => by
          ext <;> simp [mul_assoc]
        right_inv := fun y => by
          ext <;> simp [mul_assoc] }
    rw [Fintype.card_congr e2, Fintype.card_prod, Fintype.card_coe]
