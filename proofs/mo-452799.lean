-- Upstream: statements/mo-452799.lean (declaration OMA.S_mo_452799.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_452799
import Mathlib

open OMA.S_mo_452799

namespace OMA.P_mo_452799

def c1 : Configuration :=
  [(0, [(0, 20), (1, 1), (2, 1), (3, 1)]), (1, [(0, 21), (1, 0), (2, 0), (3, 0)]),
   (20, [(1, 21), (2, 21), (3, 21), (4, 0)]), (21, [(1, 20), (2, 20), (3, 20), (4, 1)])]

def c2 : Configuration :=
  [(1, [(0, 21), (1, 23), (2, 5), (3, 22)]), (5, [(0, 21), (1, 23), (3, 22), (4, 1)]),
   (21, [(1, 23), (2, 5), (3, 22), (4, 1)]), (22, [(0, 21), (1, 23), (2, 5), (4, 1)]),
   (23, [(0, 21), (2, 5), (3, 22), (4, 1)])]

def c3 : Configuration :=
  [(5, [(0, 8), (1, 23), (3, 22), (4, 8)]), (8, [(0, 5), (1, 25), (3, 24), (4, 5)]),
   (22, [(0, 24), (1, 23), (2, 5), (4, 24)]), (23, [(0, 25), (2, 5), (3, 22), (4, 25)]),
   (24, [(0, 22), (1, 25), (2, 8), (4, 22)]), (25, [(0, 23), (2, 8), (3, 24), (4, 23)])]

def c4 : Configuration :=
  [(5, [(0, 8), (1, 11), (3, 11), (4, 8)]), (8, [(0, 5), (1, 25), (3, 24), (4, 5)]),
   (11, [(0, 27), (1, 5), (3, 5), (4, 26)]), (24, [(0, 27), (1, 25), (2, 8), (4, 26)]),
   (25, [(0, 27), (2, 8), (3, 24), (4, 26)]), (26, [(0, 27), (1, 25), (2, 11), (3, 24)]),
   (27, [(1, 25), (2, 11), (3, 24), (4, 26)])]

def c5 : Configuration :=
  [(5, [(0, 8), (1, 11), (3, 11), (4, 8)]), (8, [(0, 5), (1, 13), (3, 13), (4, 5)]),
   (11, [(0, 27), (1, 5), (3, 5), (4, 13)]), (13, [(0, 28), (1, 8), (3, 8), (4, 11)]),
   (27, [(1, 28), (2, 11), (3, 28), (4, 28)]), (28, [(1, 27), (2, 13), (3, 27), (4, 27)])]

end OMA.P_mo_452799

open OMA.P_mo_452799 in
theorem OMA.solution : type_of% @OMA.S_mo_452799.main := by
  have m1 : Move initial c1 :=
    Move.insert (a := 1) (b := 2) (c := 3) (x := 4) (i := 0) (j := 1) (k := 20) (l := 21)
      (by decide)
  have m2 : Move c1 c2 :=
    Move.flip (a := 1) (b := 2) (c := 3) (d := 0) (e := 4) (i := 0) (j := 20) (k := 22)
      (l := 5) (m := 23) (by decide)
  have m3 : Move c2 c3 :=
    Move.flip (a := 1) (b := 2) (c := 3) (d := 0) (e := 4) (i := 1) (j := 21) (k := 24)
      (l := 8) (m := 25) (by decide)
  have m4 : Move c3 c4 :=
    Move.flip (a := 0) (b := 2) (c := 4) (d := 1) (e := 3) (i := 22) (j := 23) (k := 26)
      (l := 11) (m := 27) (by decide)
  have m5 : Move c4 c5 :=
    Move.unflip (a := 4) (b := 1) (c := 3) (d := 0) (e := 2) (i := 13) (j := 28) (k := 24)
      (l := 25) (m := 26) (by decide)
  have m6 : Move c5 target :=
    Move.remove (a := 1) (b := 3) (c := 4) (x := 2) (i := 11) (j := 13) (k := 27) (l := 28)
      (by decide)
  exact Relation.ReflTransGen.head m1 (Relation.ReflTransGen.head m2
    (Relation.ReflTransGen.head m3 (Relation.ReflTransGen.head m4
      (Relation.ReflTransGen.head m5 (Relation.ReflTransGen.single m6)))))
