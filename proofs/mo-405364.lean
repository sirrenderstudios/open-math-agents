-- Upstream: statements/mo-405364.lean (declaration OMA.S_mo_405364.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_405364
import Mathlib

open OMA.S_mo_405364

namespace OMA.H405364

lemma diff_apply (i j : Interval) (f : HomZero i j) (k : Interval) (x : Kernel i k) :
    differential i j f k x = ((f.2 k x : Kernel j k) : Stalk) - f.1 • (x : Stalk) := rfl

lemma mem_cycles {i j : Interval} (f : HomZero i j) :
    f ∈ Cycles i j ↔ ∀ k (x : Kernel i k), ((f.2 k x : Kernel j k) : Stalk) = f.1 • (x : Stalk) := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h k x
    have := congrArg (fun F : HomOne i j => F k x) h
    simp only [diff_apply] at this
    exact sub_eq_zero.mp this
  · intro h
    funext k
    refine LinearMap.ext fun x => ?_
    rw [diff_apply, h k x, sub_self]
    rfl

lemma cycles_off {i j : Interval} (hij : i ≠ j) (f : HomZero i j) (hf : f ∈ Cycles i j) :
    f = 0 := by
  rw [mem_cycles] at hf
  have h0 : f.1 = 0 := by
    have hx : (Pi.single 0 1 : Stalk) ∈ Kernel i j := by
      simp [Kernel, augmentation, hij]
    have := hf j ⟨_, hx⟩
    have hy : augmentation j j ((f.2 j ⟨_, hx⟩ : Kernel j j) : Stalk) = 0 := (f.2 j ⟨_, hx⟩).2
    rw [this] at hy
    simpa [augmentation] using hy
  refine Prod.ext h0 ?_
  funext k
  refine LinearMap.ext fun x => Subtype.ext ?_
  rw [hf k x, h0, zero_smul]
  rfl

end OMA.H405364

theorem OMA.solution : type_of% @OMA.S_mo_405364.main := by
  choose reps hreps using fun i j : Interval => Submodule.exists_isCompl (Boundaries i j)
  refine ⟨reps, hreps, fun i => ?_, fun i j k g f hg hf => ?_, fun i j k g f hg hf => ?_,
    fun i j k g f hg hf => ?_⟩
  · rw [OMA.H405364.mem_cycles]
    intro k x
    simp [identity]
  · rw [OMA.H405364.mem_cycles] at hf hg ⊢
    intro l x
    simp only [compZero, LinearMap.comp_apply]
    rw [hg l, hf l, smul_smul]
  · by_cases hjk : j = k
    · subst hjk
      exact Submodule.smul_mem _ _ hf
    · rw [OMA.H405364.cycles_off hjk g hg]
      show (0 : ℂ) • f ∈ reps i k
      rw [zero_smul]
      exact Submodule.zero_mem _
  · by_cases hij : i = j
    · subst hij
      have hf' := (OMA.H405364.mem_cycles f).mp hf
      have : compRight (k := k) g f = f.1 • g := by
        funext l
        refine LinearMap.ext fun x => ?_
        simp only [compRight, LinearMap.comp_apply, Pi.smul_apply, LinearMap.smul_apply]
        have : f.2 l x = f.1 • x := Subtype.ext (by rw [hf' l x]; rfl)
        rw [this, map_smul]
      rw [this]
      exact Submodule.smul_mem _ _ hg
    · rw [OMA.H405364.cycles_off hij f hf]
      have : compRight (k := k) g (0 : HomZero i j) = 0 := by
        funext l
        refine LinearMap.ext fun x => ?_
        simp [compRight]
      rw [this]
      exact Submodule.zero_mem _
