import BasisBuild
import ChartBuild
import CoordinateProof

/-!
Sharp upper bound on the size of a 10-arc in a linearly represented
projective plane of order 16. The incidence representation uses the
space of evaluations of homogeneous linear forms. It is fixed before
the subset A is chosen.
-/
open Arc146Proof Arc146Incidence
namespace PlaneBound

theorem arc_length_le_146_of_linear_system {F Point Line : Type} [CharTwoField16 F]
    (S : FinitePlane Point Line) (W : LinearSystem F S.toPlane)
    (A : List Point) (hA : A.Nodup)
    (harc : ∀ L, (S.toPlane.ptsOfBOn A L).length ≤ 10) :
    A.length ≤ 146 := by
  have hf : Coordinatized S F := by
    intro P I O U hi ho hu hoi hui hou
    obtain ⟨B⟩ := exists_basis S W P I O U hi ho hu hoi hui hou
    exact exists_frame S W P I O U B
  exact arc_length_le_146 S (coordinates_of_frames hf) A hA harc

#print axioms arc_length_le_146_of_linear_system
end PlaneBound

