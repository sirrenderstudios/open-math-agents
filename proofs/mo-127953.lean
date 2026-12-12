-- Upstream: statements/mo-127953.lean (declaration OMA.S_mo_127953.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_127953
import Mathlib

namespace OMA.S_mo_127953

section
variable {H : Type*} [Group H] (K : Subgroup H) (g : K)

def sbA (x : Integral K g) : Coc g :=
  ⟨fun n => x.val ^ n * (g ^ n)⁻¹, fun m n => by group⟩

lemma sb_conj {G : Type*} [Group G] {k a b : G} (h : k * a = b * k) (n : ℤ) :
    k * a ^ n = b ^ n * k := by
  have hb : b = k * a * k⁻¹ := by rw [h, mul_inv_cancel_right]
  rw [hb, conj_zpow]
  group

lemma sbA_ker (x : Integral K g) :
    comparison K g (Quotient.mk _ (sbA K g x)) = neutral (g : H) := by
  obtain ⟨t, ht⟩ := x.property
  refine Quotient.sound ⟨t, fun n => ?_⟩
  show t * (((x.val ^ n * (g ^ n)⁻¹ : K) : H) * (g : H) ^ n) = (1 * (g : H) ^ n) * t
  push_cast
  rw [inv_mul_cancel_right, one_mul]
  exact sb_conj ht n

def sbF : Classes K g → KernelSet K g :=
  Quotient.lift (fun x => ⟨Quotient.mk _ (sbA K g x), sbA_ker K g x⟩) (by
    rintro x y ⟨k, hk⟩
    apply Subtype.ext
    refine Quotient.sound ⟨k, fun n => ?_⟩
    show k * (x.val ^ n * (g ^ n)⁻¹ * g ^ n) = y.val ^ n * (g ^ n)⁻¹ * g ^ n * k
    rw [inv_mul_cancel_right, inv_mul_cancel_right]
    exact sb_conj (hk 0) n)

lemma sbF_bij : Function.Bijective (sbF K g) := by
  constructor
  · intro p q h
    induction p using Quotient.inductionOn with | h x => ?_
    induction q using Quotient.inductionOn with | h y => ?_
    obtain ⟨k, hk⟩ := Quotient.exact (congrArg Subtype.val h)
    have h1 : k * (x.val ^ (1 : ℤ) * (g ^ (1 : ℤ))⁻¹ * g ^ (1 : ℤ)) =
        y.val ^ (1 : ℤ) * (g ^ (1 : ℤ))⁻¹ * g ^ (1 : ℤ) * k := hk 1
    rw [inv_mul_cancel_right, inv_mul_cancel_right, zpow_one, zpow_one] at h1
    exact Quotient.sound ⟨k, fun _ => h1⟩
  · rintro ⟨c, hc⟩
    induction c using Quotient.inductionOn with | h a => ?_
    obtain ⟨t, ht⟩ := Quotient.exact hc
    have hb : ∀ m n : ℤ, a.val (m + n) * g ^ (m + n) = a.val m * g ^ m * (a.val n * g ^ n) := by
      intro m n
      rw [a.property m n, zpow_add]
      group
    have h0 : a.val 0 * g ^ (0 : ℤ) = 1 := by
      have := hb 0 0
      rw [add_zero] at this
      exact left_eq_mul.mp this
    have key : ∀ n : ℤ, a.val n * g ^ n = (a.val 1 * g) ^ n := by
      intro n
      induction n using Int.induction_on with
      | zero => rw [h0, zpow_zero]
      | succ i ih => rw [hb, ih, zpow_one, zpow_add_one]
      | pred i ih =>
        have := hb (-(i : ℤ) - 1) 1
        rw [sub_add_cancel, ih, zpow_one] at this
        rw [zpow_sub_one (a.val 1 * g), this, mul_inv_cancel_right]
    have ht1 : t * ((a.val 1 : H) * (g : H) ^ (1 : ℤ)) = (1 * (g : H) ^ (1 : ℤ)) * t := ht 1
    rw [zpow_one, one_mul] at ht1
    refine ⟨Quotient.mk _ ⟨a.val 1 * g, t, by push_cast; exact ht1⟩, Subtype.ext ?_⟩
    refine Quotient.sound ⟨1, fun n => ?_⟩
    show 1 * ((a.val 1 * g) ^ n * (g ^ n)⁻¹ * g ^ n) = a.val n * g ^ n * 1
    rw [inv_mul_cancel_right, one_mul, mul_one, key]

end

theorem sb_main :
    ∀ {H : Type*} [Group H] (K : Subgroup H) (g : K),
    (∃ e : Classes K g ≃ KernelSet K g,
      ∀ x : Integral K g, ∃ a : Coc g,
        (∀ n : ℤ, a.val n = x.val^n * (g^n)⁻¹) ∧
        (e (Quotient.mk _ x)).val = Quotient.mk _ a) ∧
    (∀ x y : Integral K g, (Quotient.mk (integralRel K g) x = Quotient.mk _ y) ↔
      (∃ k : K, k * x.val = y.val * k) ∧
      ∀ k l : K, k * x.val = y.val * k → l * x.val = y.val * l →
        ∃! c : K, c * x.val = x.val * c ∧ k * c = l) := by
  intro H _ K g
  refine ⟨⟨Equiv.ofBijective _ (sbF_bij K g), fun x => ⟨sbA K g x, fun _ => rfl, rfl⟩⟩, ?_⟩
  intro x y
  constructor
  · intro h
    obtain ⟨k, hk⟩ := Quotient.exact h
    refine ⟨⟨k, hk 0⟩, fun k l hk' hl => ⟨k⁻¹ * l, ⟨?_, by group⟩, ?_⟩⟩
    · have e1 : k⁻¹ * y.val = x.val * k⁻¹ := by
        rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, hk', mul_inv_cancel_right]
      rw [mul_assoc, hl, ← mul_assoc, e1, mul_assoc]
    · rintro c ⟨-, hc⟩
      rw [← hc]
      group
  · rintro ⟨⟨k, hk⟩, -⟩
    exact Quotient.sound ⟨k, fun _ => hk⟩

end OMA.S_mo_127953

theorem OMA.solution : type_of% @OMA.S_mo_127953.main := OMA.S_mo_127953.sb_main
