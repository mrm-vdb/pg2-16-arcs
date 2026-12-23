import Concrete
open Arc146Proof Arc146Incidence PlaneBound
namespace Model16
local infixl:65 " +F " => add16
local infixl:70 " *F " => mul16

open Pt
/-! Transcription of the project's arc146_spec_points.txt. -/
def example146 : List Pt :=
  [inf 0, aff 3 14, aff 8 4, aff 12 0, inf 1, aff 0 14,
   aff 7 11, aff 10 14, inf 5, aff 2 2, aff 12 1, aff 14 11,
   inf 7, aff 1 3, aff 14 10, aff 15 1, inf 8, aff 3 8,
   aff 10 15, aff 14 13, inf 9, aff 6 0, aff 7 13, aff 11 4,
   inf 12, inf 13, aff 1 5, aff 4 10, aff 15 6, inf 14,
   aff 0 9, aff 6 1, aff 11 3, inf 15, aff 9 8, aff 9 9,
   aff 13 10, aff 0 2, aff 11 0, aff 11 10, aff 12 4, aff 0 6,
   aff 2 10, aff 7 4, aff 10 0, aff 0 10, aff 2 15, aff 3 11,
   aff 4 5, aff 0 11, aff 3 5, aff 7 15, aff 14 3, aff 1 0,
   aff 4 1, aff 6 4, aff 15 8, aff 1 1, aff 2 9, aff 3 12,
   aff 15 15, aff 1 4, aff 8 2, aff 12 7, aff 15 0, aff 1 8,
   aff 2 11, aff 12 3, aff 15 2, aff 1 11, aff 11 6, aff 14 9,
   aff 15 10, aff 1 13, aff 15 14, aff 1 14, aff 10 6, aff 13 14,
   aff 15 3, aff 1 15, aff 3 4, aff 13 0, aff 15 11, aff 2 3,
   aff 5 1, aff 6 6, aff 11 5, aff 2 6, aff 4 2, aff 7 9,
   aff 12 13, aff 2 8, aff 6 13, aff 8 9, aff 14 7, aff 2 13,
   aff 4 3, aff 11 12, aff 14 5, aff 2 14, aff 3 1, aff 3 6,
   aff 5 15, aff 6 15, aff 3 3, aff 7 8, aff 11 13, aff 13 15,
   aff 3 13, aff 6 2, aff 10 5, aff 12 15, aff 4 7, aff 6 3,
   aff 8 13, aff 10 10, aff 5 2, aff 6 12, aff 12 2, aff 12 8,
   aff 5 5, aff 13 9, aff 14 0, aff 14 4, aff 5 8, aff 8 11,
   aff 10 7, aff 11 11, aff 5 9, aff 7 14, aff 8 14, aff 11 7,
   aff 6 5, aff 7 0, aff 10 12, aff 13 4, aff 7 1, aff 7 6,
   aff 9 6, aff 9 12, aff 14 8, aff 9 2, aff 9 10, aff 10 1,
   aff 12 5, aff 10 9]

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
theorem example146_nodup : example146.Nodup := by decide +kernel
theorem example146_length : example146.length = 146 := by decide +kernel

theorem example146_max (L : Pt) :
    (PG.toPlane.ptsOfBOn example146 L).length ≤ 10 := by
  have hall : projectiveList.all (fun K =>
      decide ((example146.filter (fun P => inc P K)).length ≤ 10)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp hall L (pmem L))

#print axioms example146_max
end Model16
