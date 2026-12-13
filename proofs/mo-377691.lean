-- Upstream: statements/mo-377691.lean (declaration OMA.S_mo_377691.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_377691
import Mathlib

open OMA.S_mo_377691

theorem OMA.solution : type_of% @OMA.S_mo_377691.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold doldInvolution
    refine Continuous.prodMk (continuous_pi fun i => ?_) (Continuous.subtype_mk ?_ _)
    · exact continuous_star.comp ((continuous_apply i).comp continuous_fst)
    · exact continuous_neg.comp (continuous_subtype_val.comp continuous_snd)
  · intro p
    exact Prod.ext (funext fun i => by simp [doldInvolution]) (Subtype.ext (by simp [doldInvolution]))
  · rintro ⟨z, x⟩ h
    have h2 := congrArg (fun q => (q.2 : ℂ)) h
    simp only [doldInvolution] at h2
    have h3 : (x : ℂ) = 0 := by linear_combination (-1 / 2 : ℂ) * h2
    have hx := x.2
    rw [h3] at hx
    simp at hx
  · intro c z x
    ext i
    simp [doldInvolution]
