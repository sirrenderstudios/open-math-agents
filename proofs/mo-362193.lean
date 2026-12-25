import OMAStatements.S_mo_362193

private lemma check_cube :
    ∀ p ∈ Finset.range 500, p.Prime → p % 3 = 1 →
      (2 ^ ((p - 1) / 3) % p = 1 ↔ ∃ x ∈ Finset.range 23, ∃ y ∈ Finset.range 5, p = x ^ 2 + 27 * y ^ 2) := by
  decide +kernel

private lemma check_fourth :
    ∀ p ∈ Finset.range 500, p.Prime → p % 4 = 1 →
      (2 ^ ((p - 1) / 4) % p = 1 ↔ ∃ x ∈ Finset.range 23, ∃ y ∈ Finset.range 3, p = x ^ 2 + 64 * y ^ 2) := by
  decide +kernel

theorem OMA.solution : type_of% @OMA.S_mo_362193.main := by
  constructor
  · intro p hp hpr hmod
    rw [check_cube p (Finset.mem_range.mpr hp) hpr hmod]
    constructor
    · rintro ⟨x, _, y, _, h⟩; exact ⟨x, y, h⟩
    · rintro ⟨x, y, h⟩
      exact ⟨x, Finset.mem_range.mpr (by nlinarith), y, Finset.mem_range.mpr (by nlinarith), h⟩
  · intro p hp hpr hmod
    rw [check_fourth p (Finset.mem_range.mpr hp) hpr hmod]
    constructor
    · rintro ⟨x, _, y, _, h⟩; exact ⟨x, y, h⟩
    · rintro ⟨x, y, h⟩
      exact ⟨x, Finset.mem_range.mpr (by nlinarith), y, Finset.mem_range.mpr (by nlinarith), h⟩
