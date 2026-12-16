-- Upstream: statements/mo-362613.lean (declaration OMA.S_mo_362613.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_362613
import Mathlib

open OMA.S_mo_362613

theorem OMA.solution : type_of% @OMA.S_mo_362613.main := by
  have hext : ∀ M N : Mat2, M.a = N.a → M.b = N.b → M.c = N.c → M.d = N.d → M = N := by
    rintro ⟨a, b, c, d⟩ ⟨a', b', c', d'⟩ h1 h2 h3 h4
    simp only at h1 h2 h3 h4
    subst h1 h2 h3 h4; rfl
  have massoc : ∀ M N L : Mat2, Mat2.mul (Mat2.mul M N) L = Mat2.mul M (Mat2.mul N L) := by
    intro M N L
    apply hext <;> simp only [Mat2.mul] <;> ring
  have mid : ∀ M : Mat2, Mat2.mul M Mat2.id = M := by
    intro M; apply hext <;> simp only [Mat2.mul, Mat2.id] <;> ring
  have idm : ∀ M : Mat2, Mat2.mul Mat2.id M = M := by
    intro M; apply hext <;> simp only [Mat2.mul, Mat2.id] <;> ring
  have zeroHT : IsHodgeTate Mat2.zero := by
    refine ⟨Mat2.id, Mat2.id, 0, 0, mid _, mid _, ?_⟩
    apply hext <;> simp [Mat2.mul, Mat2.id, Mat2.zero, Mat2.diag]
  -- part 3
  have p3 : ∀ (Θ : Mat2), HasHodgeTateSenWeights Θ 1 → (IsHodgeTate Θ ↔ Θ = Mat2.zero) := by
    rintro ⟨a, b, c, d⟩ ⟨htr, hdet⟩
    simp only [Mat2.trace, Mat2.det, Nat.cast_one, sub_self] at htr hdet
    constructor
    · rintro ⟨P, Q, w₁, w₂, hPQ, hQP, hD⟩
      set Θ : Mat2 := ⟨a, b, c, d⟩ with hΘ
      have hsq : Mat2.mul Θ Θ = Mat2.zero := by
        apply hext <;> simp only [Mat2.mul, Mat2.zero, hΘ]
        · linear_combination a * htr - hdet
        · linear_combination b * htr
        · linear_combination c * htr
        · linear_combination d * htr - hdet
      have hT : Θ = Mat2.mul (Mat2.mul P (Mat2.diag w₁ w₂)) Q := by
        rw [← hD]
        simp only [massoc]
        rw [hPQ, mid, ← massoc, hPQ, idm]
      have hD2 : Mat2.mul (Mat2.diag w₁ w₂) (Mat2.diag w₁ w₂) = Mat2.zero := by
        have e : Mat2.mul (Mat2.diag w₁ w₂) (Mat2.diag w₁ w₂) =
            Mat2.mul (Mat2.mul Q (Mat2.mul Θ Θ)) P := by
          have hQPX : ∀ X, Mat2.mul Q (Mat2.mul P X) = X := fun X => by
            rw [← massoc, hQP, idm]
          rw [hT]
          simp only [massoc, hQPX, hQP, mid]
        rw [e, hsq]
        apply hext <;> simp [Mat2.mul, Mat2.zero]
      have h1 : (w₁ : ℚ) = 0 := by
        have := congrArg Mat2.a hD2
        simp [Mat2.mul, Mat2.diag, Mat2.zero] at this
        exact_mod_cast this
      have h2 : (w₂ : ℚ) = 0 := by
        have := congrArg Mat2.d hD2
        simp [Mat2.mul, Mat2.diag, Mat2.zero] at this
        exact_mod_cast this
      rw [hT, h1, h2]
      apply hext <;> simp [Mat2.mul, Mat2.diag, Mat2.zero]
    · intro h; rw [h]; exact zeroHT
  refine ⟨?_, ?_, p3, ?_⟩
  · rintro k ⟨a, b, c, d⟩ hk ⟨htr, hdet⟩
    simp only [Mat2.trace, Mat2.det] at htr hdet
    have hk' : (1 : ℚ) < k := by exact_mod_cast hk
    by_cases ha : a = 0
    · subst ha
      have hkd : (k : ℚ) = d + 1 := by linarith
      have hd : d ≠ 0 := by intro h; rw [h] at hkd; linarith
      have hbc : b * c = 0 := by linarith
      refine ⟨⟨b, d, d, -c⟩, ⟨c / d ^ 2, 1 / d, 1 / d, -b / d ^ 2⟩, (k : ℤ) - 1, 0, ?_, ?_, ?_⟩ <;>
      rcases mul_eq_zero.mp hbc with h | h <;> subst h <;> apply hext <;>
        simp only [Mat2.mul, Mat2.id, Mat2.diag] <;> push_cast <;> (try rw [hkd]) <;>
        field_simp <;> ring
    · have hd : d = b * c / a := by field_simp; linarith
      subst hd
      have hkd : (k : ℚ) = a + b * c / a + 1 := by linarith
      have hD : a * a + b * c ≠ 0 := by
        intro h
        have : a + b * c / a = 0 := by field_simp; linarith
        linarith
      have hD2 : a ^ 2 + b * c ≠ 0 := by rwa [sq]
      have hD3 : c * b + a ^ 2 ≠ 0 := by rw [mul_comm, add_comm]; exact hD2
      refine ⟨⟨a, b, c, -a⟩, ⟨a / (a ^ 2 + b * c), b / (a ^ 2 + b * c), c / (a ^ 2 + b * c),
        -a / (a ^ 2 + b * c)⟩, (k : ℤ) - 1, 0, ?_, ?_, ?_⟩ <;> apply hext <;>
        simp only [Mat2.mul, Mat2.id, Mat2.diag] <;> push_cast <;> (try rw [hkd]) <;>
        first | (field_simp; done) | (field_simp; ring1) | (rw [← div_self hD2]; ring1) | ring1
  · rintro ⟨a, b, c, d⟩ hw ⟨m, hm, hpow⟩
    obtain ⟨htr, hdet⟩ := hw
    simp only [Mat2.trace, Mat2.det, Nat.cast_one, sub_self] at htr hdet
    have hp : ∀ n : ℕ, Mat2.pow (Mat2.add Mat2.id ⟨a, b, c, d⟩) n =
        ⟨1 + n * a, n * b, n * c, 1 + n * d⟩ := by
      intro n
      induction n with
      | zero => apply hext <;> simp [Mat2.pow, Mat2.id]
      | succ n ih =>
        rw [Mat2.pow, ih]
        apply hext <;> simp only [Mat2.mul, Mat2.add, Mat2.id] <;> push_cast
        · linear_combination (-(n : ℚ)) * hdet + ((n : ℚ) * a) * htr
        · linear_combination ((n : ℚ) * b) * htr
        · linear_combination ((n : ℚ) * c) * htr
        · linear_combination ((n : ℚ) * d) * htr - (n : ℚ) * hdet
    rw [hp] at hpow
    have hm' : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
    have ea := congrArg Mat2.a hpow
    have eb := congrArg Mat2.b hpow
    have ec := congrArg Mat2.c hpow
    have ed := congrArg Mat2.d hpow
    simp only [Mat2.id] at ea eb ec ed
    have : a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · have : (m : ℚ) * a = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_left hm'
      · exact (mul_eq_zero.mp eb).resolve_left hm'
      · exact (mul_eq_zero.mp ec).resolve_left hm'
      · have : (m : ℚ) * d = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_left hm'
    obtain ⟨rfl, rfl, rfl, rfl⟩ := this
    exact zeroHT
  · intro h
    have hw : HasHodgeTateSenWeights ⟨0, 1, 0, 0⟩ 1 := by
      simp [HasHodgeTateSenWeights, Mat2.trace, Mat2.det]
    have := (p3 _ hw).mp (h _ hw ⟨rfl, rfl, rfl⟩)
    have := congrArg Mat2.b this
    simp [Mat2.zero] at this
