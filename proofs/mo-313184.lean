-- Upstream: statements/mo-313184.lean (declaration OMA.S_mo_313184.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_313184
import Mathlib

namespace OMA.S_mo_313184

theorem sb_assoc {m n p q : ℕ} (A : Fin m → Fin n → ℚ) (B : Fin n → Fin p → ℚ)
    (C : Fin p → Fin q → ℚ) :
    matMul m p q (matMul m n p A B) C = matMul m n q A (matMul n p q B C) := by
  funext i k
  simp only [matMul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem sb_mul_add {m n p : ℕ} (A : Fin m → Fin n → ℚ) (B C : Fin n → Fin p → ℚ) :
    matMul m n p A (B + C) = matMul m n p A B + matMul m n p A C := by
  funext i k; simp [matMul, mul_add, Finset.sum_add_distrib]

theorem sb_add_mul {m n p : ℕ} (A B : Fin m → Fin n → ℚ) (C : Fin n → Fin p → ℚ) :
    matMul m n p (A + B) C = matMul m n p A C + matMul m n p B C := by
  funext i k; simp [matMul, add_mul, Finset.sum_add_distrib]

theorem sb_mul_sub {m n p : ℕ} (A : Fin m → Fin n → ℚ) (B C : Fin n → Fin p → ℚ) :
    matMul m n p A (B - C) = matMul m n p A B - matMul m n p A C := by
  funext i k; simp [matMul, mul_sub, Finset.sum_sub_distrib]

theorem sb_sub_mul {m n p : ℕ} (A B : Fin m → Fin n → ℚ) (C : Fin n → Fin p → ℚ) :
    matMul m n p (A - B) C = matMul m n p A C - matMul m n p B C := by
  funext i k; simp [matMul, sub_mul, Finset.sum_sub_distrib]

theorem sb_mul_zero {m n p : ℕ} (A : Fin m → Fin n → ℚ) :
    matMul m n p A 0 = 0 := by
  funext i k; simp [matMul]

theorem sb_zero_mul {m n p : ℕ} (C : Fin n → Fin p → ℚ) :
    matMul m n p 0 C = 0 := by
  funext i k; simp [matMul]

theorem sb_one_mul {m n : ℕ} (C : Fin m → Fin n → ℚ) :
    matMul m m n (fun i j => if i = j then 1 else 0) C = C := by
  funext i k; simp [matMul]

theorem sb_mul_one {m n : ℕ} (C : Fin m → Fin n → ℚ) :
    matMul m n n C (fun i j => if i = j then 1 else 0) = C := by
  funext i k; simp [matMul]

theorem sb_push {t : ℕ} (XL XR : Fin t → Fin t → ℚ) (XA XI : Fin 3 → Fin 3 → ℚ)
    (ι : Fin t → Fin 3 → ℚ) (π : Fin 3 → Fin t → ℚ)
    (h1 : matMul t 3 3 ι XA = matMul t t 3 XL ι) (h2 : matMul 3 t t π XR = matMul 3 3 t XI π)
    (P Q : Fin 3 → Fin 3 → ℚ) :
    matMul t t t XL (matMul t 3 t (matMul t 3 3 ι P) π) +
        matMul t t t (matMul t 3 t (matMul t 3 3 ι Q) π) XR =
      matMul t 3 t (matMul t 3 3 ι (matMul 3 3 3 XA P + matMul 3 3 3 Q XI)) π := by
  rw [sb_mul_add, sb_add_mul]
  congr 1
  · rw [← sb_assoc XL (matMul t 3 3 ι P) π, ← sb_assoc XL ι P, ← h1, sb_assoc ι XA P]
  · rw [sb_assoc (matMul t 3 3 ι Q) π XR, h2, ← sb_assoc (matMul t 3 3 ι Q) XI π,
      sb_assoc ι Q XI]

theorem sb_pull {t : ℕ} (XT : Fin t → Fin t → ℚ) (XA XI : Fin 3 → Fin 3 → ℚ)
    (ιA ιI : Fin t → Fin 3 → ℚ) (πA πI : Fin 3 → Fin t → ℚ)
    (hA : matMul 3 t 3 πA ιA = fun i j => if i = j then 1 else 0)
    (hI : matMul 3 t 3 πI ιI = fun i j => if i = j then 1 else 0)
    (h1 : matMul 3 t t πA XT = matMul 3 3 t XA πA) (h2 : matMul t 3 3 ιI XI = matMul t t 3 XT ιI)
    (C : Fin 3 → Fin 3 → ℚ) (S : Fin t → Fin t → ℚ)
    (h : matMul t 3 t (matMul t 3 3 ιA C) πI = matMul t t t S XT - matMul t t t XT S) :
    C = matMul 3 3 3 (matMul 3 t 3 (matMul 3 t t πA S) ιI) XI -
      matMul 3 3 3 XA (matMul 3 t 3 (matMul 3 t t πA S) ιI) := by
  calc C = matMul 3 t 3 (matMul 3 t t πA (matMul t 3 t (matMul t 3 3 ιA C) πI)) ιI := by
        rw [← sb_assoc πA (matMul t 3 3 ιA C) πI, ← sb_assoc πA ιA C, hA, sb_one_mul,
          sb_assoc C πI ιI, hI, sb_mul_one]
    _ = matMul 3 t 3 (matMul 3 t t πA (matMul t t t S XT - matMul t t t XT S)) ιI := by rw [h]
    _ = _ := by
        rw [sb_mul_sub, sb_sub_mul]
        congr 1
        · rw [← sb_assoc πA S XT, sb_assoc (matMul 3 t t πA S) XT ιI, ← h2,
            ← sb_assoc (matMul 3 t t πA S) ιI XI]
        · rw [← sb_assoc πA XT S, h1, sb_assoc XA πA S, sb_assoc XA (matMul 3 t t πA S) ιI]

theorem sb_XA : X_A = fun i j => if i = 1 ∧ j = 0 then 1 else 0 := by
  funext i j; fin_cases i <;> fin_cases j <;> rfl
theorem sb_YA : Y_A = fun i j => if i = 2 ∧ j = 0 then 1 else 0 := by
  funext i j; fin_cases i <;> fin_cases j <;> rfl
theorem sb_XI : X_I = fun i j => if i = 0 ∧ j = 1 then 1 else 0 := by
  funext i j; fin_cases i <;> fin_cases j <;> rfl
theorem sb_YI : Y_I = fun i j => if i = 0 ∧ j = 2 then 1 else 0 := by
  funext i j; fin_cases i <;> fin_cases j <;> rfl

theorem sb_notExt : ¬ Ext1Zero 3 3 X_I Y_I X_A Y_A := by
  intro h
  obtain ⟨S, h1, h2⟩ := h (fun i j => if i = 1 ∧ j = 1 then 1 else 0) 0
    (by funext i k; fin_cases i <;> fin_cases k <;>
          simp [matMul, Fin.sum_univ_three, sb_XA, sb_XI])
    (by funext i k; fin_cases i <;> fin_cases k <;>
          simp [matMul, Fin.sum_univ_three, sb_XA, sb_YI])
    (by funext i k; fin_cases i <;> fin_cases k <;>
          simp [matMul, Fin.sum_univ_three, sb_YA, sb_XI])
    (by funext i k; fin_cases i <;> fin_cases k <;>
          simp [matMul, Fin.sum_univ_three, sb_YA, sb_YI])
  have a := congrFun (congrFun h1 1) 1
  have b := congrFun (congrFun h2 1) 2
  have c := congrFun (congrFun h2 2) 1
  simp [matMul, Fin.sum_univ_three, sb_XA, sb_XI, sb_YA, sb_YI] at a b c
  linarith

theorem sb_main : type_of% @main := by
  refine ⟨⟨fun a b c => ⟨?_, ?_, ?_⟩, fun a ha => ?_, fun a b ha hb => ?_, ?_, ?_⟩, ?_, ?_, ?_,
    sb_notExt, ?_⟩
  · funext i; fin_cases i <;> simp [algMul] <;> ring
  · funext i; fin_cases i <;> simp [algMul] <;> ring
  · funext i; fin_cases i <;> simp [algMul, algOne]
  · refine ⟨![(a 0)⁻¹, -(a 1) / (a 0) ^ 2, -(a 2) / (a 0) ^ 2], ?_⟩
    funext i; fin_cases i <;> simp [algMul, algOne] <;> field_simp <;> ring
  · funext i; fin_cases i <;> simp [algMul, ha, hb]
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> funext i k <;> fin_cases i <;> fin_cases k <;>
      simp [matMul, Fin.sum_univ_three, sb_XA, sb_YA]
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> funext i k <;> fin_cases i <;> fin_cases k <;>
      simp [matMul, Fin.sum_univ_three, sb_XI, sb_YI]
  · intro F G ⟨hx, hy⟩ hGF
    have hF11 : F 1 1 = 0 := by
      have := congrFun (congrFun hx 1) 0
      simp [matMul, Fin.sum_univ_three, sb_XA, sb_XI] at this; linarith
    have hF21 : F 2 1 = 0 := by
      have := congrFun (congrFun hx 2) 0
      simp [matMul, Fin.sum_univ_three, sb_XA, sb_XI] at this; linarith
    have hF12 : F 1 2 = 0 := by
      have := congrFun (congrFun hy 1) 0
      simp [matMul, Fin.sum_univ_three, sb_YA, sb_YI] at this; linarith
    have hF22 : F 2 2 = 0 := by
      have := congrFun (congrFun hy 2) 0
      simp [matMul, Fin.sum_univ_three, sb_YA, sb_YI] at this; linarith
    have p1 : G 1 0 * F 0 1 = 1 := by
      have := congrFun (congrFun hGF 1) 1
      simp [matMul, Fin.sum_univ_three, hF11, hF21] at this; linarith
    have p2 : G 1 0 * F 0 2 = 0 := by
      have := congrFun (congrFun hGF 1) 2
      simp [matMul, Fin.sum_univ_three, hF12, hF22] at this
      rcases this with h | h <;> simp [h]
    have p3 : G 2 0 * F 0 2 = 1 := by
      have := congrFun (congrFun hGF 2) 2
      simp [matMul, Fin.sum_univ_three, hF12, hF22] at this; linarith
    have : (1 : ℚ) = 0 := by
      calc (1 : ℚ) = (G 1 0 * F 0 1) * (G 2 0 * F 0 2) := by rw [p1, p3]; ring
        _ = (G 1 0 * F 0 2) * (G 2 0 * F 0 1) := by ring
        _ = 0 := by rw [p2]; ring
    exact one_ne_zero this
  · intro n X_N Y_N _ CX CY h1 h2 h3 h4
    refine ⟨fun i k => if k = 1 then CX i 0 else if k = 2 then CY i 0 else 0, ?_, ?_⟩
    · funext i k
      have a1 := congrFun (congrFun h1 i) 0
      have a2 := congrFun (congrFun h2 i) 0
      simp [matMul, Fin.sum_univ_three, sb_XA, sb_YA] at a1 a2
      fin_cases k <;> simp [matMul, Fin.sum_univ_three, sb_XA] <;> linarith
    · funext i k
      have a3 := congrFun (congrFun h3 i) 0
      have a4 := congrFun (congrFun h4 i) 0
      simp [matMul, Fin.sum_univ_three, sb_XA, sb_YA] at a3 a4
      fin_cases k <;> simp [matMul, Fin.sum_univ_three, sb_YA] <;> linarith
  · intro m X_M Y_M _ CX CY h1 h2 h3 h4
    refine ⟨fun i k => if i = 1 then -CX 0 k else if i = 2 then -CY 0 k else 0, ?_, ?_⟩
    · funext i k
      have a1 := congrFun (congrFun h1 0) k
      have a3 := congrFun (congrFun h3 0) k
      simp [matMul, Fin.sum_univ_three, sb_XI, sb_YI] at a1 a3
      fin_cases i <;> simp [matMul, Fin.sum_univ_three, sb_XI] <;> linarith
    · funext i k
      have a2 := congrFun (congrFun h2 0) k
      have a4 := congrFun (congrFun h4 0) k
      simp [matMul, Fin.sum_univ_three, sb_XI, sb_YI] at a2 a4
      fin_cases i <;> simp [matMul, Fin.sum_univ_three, sb_YI] <;> linarith
  · intro t XT YT ⟨ιA, πA, ⟨hxA, hyA⟩, ⟨hxA', hyA'⟩, hA⟩ ⟨ιI, πI, ⟨hxI, hyI⟩, ⟨hxI', hyI'⟩, hI⟩ hT
    apply sb_notExt
    intro CX CY c1 c2 c3 c4
    obtain ⟨S, e1, e2⟩ := hT (matMul t 3 t (matMul t 3 3 ιA CX) πI)
      (matMul t 3 t (matMul t 3 3 ιA CY) πI)
      (by rw [sb_push XT XT X_A X_I ιA πI hxA hxI' CX CX, c1, sb_mul_zero, sb_zero_mul])
      (by rw [sb_push XT YT X_A Y_I ιA πI hxA hyI' CY CX, c2, sb_mul_zero, sb_zero_mul])
      (by rw [sb_push YT XT Y_A X_I ιA πI hyA hxI' CX CY, c3, sb_mul_zero, sb_zero_mul])
      (by rw [sb_push YT YT Y_A Y_I ιA πI hyA hyI' CY CY, c4, sb_mul_zero, sb_zero_mul])
    exact ⟨_, sb_pull XT X_A X_I ιA ιI πA πI hA hI hxA' hxI CX S e1,
      sb_pull YT Y_A Y_I ιA ιI πA πI hA hI hyA' hyI CY S e2⟩

end OMA.S_mo_313184

theorem OMA.solution : type_of% @OMA.S_mo_313184.main := OMA.S_mo_313184.sb_main
