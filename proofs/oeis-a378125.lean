-- Upstream: statements/oeis-a378125.lean (declaration OMA.S_oeis_a378125.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_oeis_a378125
import Mathlib

namespace OMA.P_oeis_a378125

theorem main_proof : type_of% @OMA.S_oeis_a378125.main := by
  decide

end OMA.P_oeis_a378125

theorem OMA.solution : type_of% @OMA.S_oeis_a378125.main := OMA.P_oeis_a378125.main_proof
