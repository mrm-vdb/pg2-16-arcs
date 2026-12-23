import Frames
open Arc146Proof Arc146Incidence
namespace PlaneBound
variable {F Point Line : Type} [CharTwoField16 F]
attribute [local instance] CharTwoField16.decEq
local infixl:65 " +F " => CharTwoField16.add
local infixl:70 " *F " => CharTwoField16.mul
local notation "zF" => (CharTwoField16.zero : F)
local notation "oF" => (CharTwoField16.one : F)

/-- Incidence cut out by a linear system: its nonzero words have precisely
the lines as zero sets. In PG(2,F) one takes evaluations of homogeneous
linear forms on fixed representatives of the projective points. -/
structure LinearSystem (F : Type) [CharTwoField16 F] (G : Plane Point Line) where
  word : (Point → F) → Prop
  add : ∀ f g, word f → word g → word (fun p => CharTwoField16.add (f p) (g p))
  scale : ∀ a f, word f → word (fun p => CharTwoField16.mul a (f p))
  equations : ∀ L, ∃ f, word f ∧ ∀ p, G.incident p L = true ↔ f p = CharTwoField16.zero
  lines : ∀ f, word f → (∃ p, f p ≠ CharTwoField16.zero) →
    ∃ L, ∀ p, G.incident p L = true ↔ f p = CharTwoField16.zero

structure Basis (G : Plane Point Line) (W : LinearSystem F G) (P : Point) (I O U : Line) where
  X : Point → F
  Y : Point → F
  Z : Point → F
  hx : W.word X
  hy : W.word Y
  hz : W.word Z
  px : X P = zF
  py : Y P = zF
  pz : Z P ≠ zF
  origin : ∀ p, X p = zF → Y p = zF → p = P
  hor : ∀ p, G.incident p I = true ↔ Y p = zF
  vert : ∀ p, G.incident p O = true ↔ X p = zF
  diag : ∀ p, G.incident p U = true ↔ Y p +F X p = zF
  witness : ∃ p, X p = zF ∧ Y p ≠ zF
end PlaneBound

