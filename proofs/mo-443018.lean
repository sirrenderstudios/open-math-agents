-- Upstream: statements/mo-443018.lean (declaration OMA.S_mo_443018.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_443018
import Mathlib

open OMA.S_mo_443018

theorem OMA.solution : type_of% @OMA.S_mo_443018.main := by
  refine ⟨fun M _ => ⟨fun f g h => AddMonoidHom.ext_nat h, fun x => ⟨multiplesHom M x, by simp⟩⟩,
    fun G _ => ⟨fun f g h => AddMonoidHom.ext_int (by simpa using DFunLike.congr_fun h 1),
      fun h => ⟨zmultiplesHom G (h 1), AddMonoidHom.ext_nat (by simp)⟩⟩,
    fun K _ f hf => ?_, fun n hn q => ⟨q / n, by rw [zsmul_eq_mul]; field_simp⟩,
    fun H ⟨q, hq, h0⟩ => ⟨q.num, Rat.num_ne_zero.mpr h0, by
      have := H.zsmul_mem hq q.den
      rwa [zsmul_eq_mul, mul_comm, Int.cast_natCast, Rat.mul_den_eq_num] at this⟩⟩
  haveI : CharZero K := ⟨fun a b h => by
    have h' : f a = f b := by simpa using h
    exact_mod_cast hf h'⟩
  exact ⟨Rat.castHom K, RingHom.ext_int _ _, fun g _ => RingHom.ext_rat _ _⟩
