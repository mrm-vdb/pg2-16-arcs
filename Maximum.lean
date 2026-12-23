import Upper
import Lower

namespace Model16

/-- In PG(2,16), 146 is the maximum size of a set meeting each line
    in at most ten points. Lists here have no repeated points. -/
theorem maximum_146 :
    (∃ A : List Pt, A.Nodup ∧ A.length = 146 ∧
        ∀ L, (A.filter (fun p => inc p L)).length ≤ 10) ∧
    (∀ A : List Pt, A.Nodup →
        (∀ L, (A.filter (fun p => inc p L)).length ≤ 10) → A.length ≤ 146) := by
  exact ⟨⟨example146,example146_nodup,example146_length,example146_max⟩,upper146⟩

#print axioms maximum_146

end Model16
