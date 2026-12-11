-- Upstream: statements/mo-358259.lean (declaration OMA.S_mo_358259.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_358259
import Mathlib

open OMA.S_mo_358259

namespace SB358259

lemma fs : ∀ (r : Nat) (f : Fin r → Int), finIntSum r f = ∑ i, f i
  | 0, f => by simp [finIntSum]
  | r + 1, f => by rw [finIntSum, fs r, Fin.sum_univ_castSucc]; rfl

lemma ppn (z : Int) : 0 ≤ OMA.S_mo_358259.posPart z := by unfold OMA.S_mo_358259.posPart; split_ifs <;> omega

lemma ppd (a : Int) : lineH0 a - lineH1 a = a + 1 := by
  unfold lineH0 lineH1 OMA.S_mo_358259.posPart; split_ifs <;> omega

lemma chi_eq {r : Nat} (E : P1Bundle r) : bundleChi E = detDeg E + r := by
  unfold bundleChi bundleH0 bundleH1 detDeg
  rw [fs, fs, fs, ← Finset.sum_sub_distrib]
  simp only [ppd, Finset.sum_add_distrib]
  simp

lemma det_twist {r : Nat} (E : P1Bundle r) (m : Int) :
    detDeg (bundleTwist E m) = detDeg E + r * m := by
  unfold detDeg bundleTwist; rw [fs, fs]; simp [Finset.sum_add_distrib]

lemma lb_det (x : Int) : detDeg (lineBundle x) = x := by simp [detDeg, lineBundle, finIntSum]
lemma lb_h0 (x : Int) : bundleH0 (lineBundle x) = OMA.S_mo_358259.posPart (x + 1) := by
  simp [bundleH0, lineBundle, finIntSum, lineH0]
lemma lb_h1 (x : Int) : bundleH1 (lineBundle x) = OMA.S_mo_358259.posPart (-x - 1) := by
  simp [bundleH1, lineBundle, finIntSum, lineH1]

lemma pdet {g p : Nat} {d : Int} {E : P1Bundle (p + 1)} (h : IsPencilPushforward g p d E) :
    detDeg E = d - ((g : Int) + (p : Int)) := by
  unfold IsPencilPushforward curveChi at h; rw [chi_eq] at h; push_cast at h; omega

lemma h1n (a : Int) : 0 ≤ lineH1 a := ppn _

lemma h1z {r : Nat} (E : P1Bundle r) : bundleH1 E = 0 ↔ ∀ j, -1 ≤ E.splits j := by
  unfold bundleH1; rw [fs, Finset.sum_eq_zero_iff_of_nonneg (fun j _ => h1n _)]
  simp only [Finset.mem_univ, true_implies, lineH1, OMA.S_mo_358259.posPart]
  constructor
  · intro h j; have := h j; split_ifs at this <;> omega
  · intro h j; have := h j; split_ifs <;> omega

end SB358259

open SB358259 in
theorem OMA.solution : type_of% @OMA.S_mo_358259.main := by
  show Part1 ∧ Part2 ∧ Part3 ∧ Part4
  unfold Part1 Part2 Part3 Part4
  refine ⟨⟨fun r E => chi_eq E, fun r E m => ⟨det_twist E m, ?_⟩, fun r E E' h => ?_,
    fun g p E0 Ed d h0 hd => ?_⟩, ⟨fun g p d E h => pdet h, fun g p E0 R h0 hR => ?_,
    fun g p d R E h hR => ?_⟩, ⟨fun r E => ?_, fun g p d E h => ?_, fun g p d E h => ?_⟩,
    ⟨fun r E => ⟨h1z E, ?_⟩, fun r E h => ?_, fun g E h h0 => ?_, fun p E h0 h1 => ?_⟩⟩
  · rw [chi_eq, chi_eq, det_twist]; ring
  · rw [chi_eq, chi_eq] at h; omega
  · rw [pdet h0, pdet hd]; ring
  · have := pdet h0; push_cast at hR; refine ⟨by linarith, by omega, by linarith⟩
  · show 2 * detDeg (lineBundle (detDeg E)) = _
    rw [lb_det, pdet h]; push_cast at hR; linarith
  · unfold bundleH1 bundleH0 bundleTwist bundleDual; rw [fs, fs]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [lineH0, lineH1]; congr 1; ring
  · have hd := pdet h
    simp only [detLineBundle, lb_h0, lb_h1, hd]; unfold OMA.S_mo_358259.posPart
    refine ⟨fun hh => ⟨?_, ?_⟩, fun hh => ⟨?_, ?_⟩⟩ <;> split_ifs <;> omega
  · have hd := pdet h
    simp only [detLineBundle, lb_h0, lb_det, hd]; unfold OMA.S_mo_358259.posPart
    refine ⟨?_, ?_, ?_⟩ <;> (try split_ifs) <;> omega
  · rw [h1z]; simp only [bundleTwist]; exact forall_congr' fun j => by omega
  · have h' := (h1z _).1 h; simp only [bundleTwist] at h'
    have h1 : bundleH1 E = 0 := (h1z E).2 fun j => by have := h' j; omega
    refine ⟨?_, ?_⟩
    · unfold detDeg; rw [fs]; exact Finset.sum_nonneg fun j _ => by have := h' j; omega
    · have := chi_eq E; unfold bundleChi at this; omega
  · have hd := pdet h; unfold detDeg at hd; rw [fs, Fin.sum_univ_two] at hd
    simp only [Fin.zero_eta, Fin.mk_one] at *
    push_cast at hd; omega
  · have hj := (h1z E).1 h1
    have hn : ∀ j, 0 ≤ E.splits j + 1 := fun j => by have := hj j; omega
    have hs : ∑ j, (E.splits j + 1) = 1 := by
      have : bundleH0 E = ∑ j, (E.splits j + 1) := by
        unfold bundleH0; rw [fs]; refine Finset.sum_congr rfl fun j _ => ?_
        have := hj j; unfold lineH0 OMA.S_mo_358259.posPart; rw [if_pos (by omega)]
      rw [← this, h0]
    obtain ⟨i, hi⟩ : ∃ i, 1 ≤ E.splits i + 1 := by
      by_contra hc; push_neg at hc
      have : ∑ j, (E.splits j + 1) = 0 :=
        Finset.sum_eq_zero fun j _ => by have := hc j; have := hn j; omega
      omega
    refine ⟨i, fun j => ?_⟩
    split_ifs with hji
    · subst hji
      have := Finset.single_le_sum (f := fun k => E.splits k + 1) (fun k _ => hn k)
        (Finset.mem_univ j)
      (try simp only at this); omega
    · have hle : ∑ k ∈ ({i, j} : Finset (Fin (p + 1))), (E.splits k + 1) ≤
          ∑ k, (E.splits k + 1) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun k _ _ => hn k)
      rw [Finset.sum_pair (Ne.symm hji)] at hle
      have := hn j; omega
