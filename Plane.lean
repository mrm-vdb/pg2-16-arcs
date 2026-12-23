import Reduction
import Factors
import Incidence

/-!
# The arc upper bound conditional on the coordinate lemma

The one remaining hypothesis in addition to the incidence plane is
"HasPencilCoordinates". It concerns ordinary affine counts, multiplicities
and the polynomial change of chart. The target does not assume any gap
in the possible line sizes or the impossibility of a triple.
-/

open Arc146Proof Arc146Counting Arc146Incidence
namespace PlaneBound

variable {F Point Line : Type} [CharTwoField16 F]
attribute [local instance] CharTwoField16.decEq
local infixl:65 " +F " => CharTwoField16.add
local infixl:70 " *F " => CharTwoField16.mul
local notation "zF" => (CharTwoField16.zero : F)
local notation "oF" => (CharTwoField16.one : F)

/-- Affine chart at shear parameter t. The last identity encodes the
    polynomial of the vertical excesses read in reverse coefficient order. -/
structure AffineData (c : Nat → F) (t : F) where
  pts : List (F × F)
  e : Nat
  he : e ≤ 7
  hc : pts.length + e = 119
  rs : List F
  hnd : rs.Nodup
  hr : 9 ≤ rs.length + e
  parallel : ∀ u ∈ rs, ∀ a : F, 7 ≤
      (pts.filter (fun p => (p.1 +F u *F p.2) == a)).length
  residual : List F
  hrlen : residual.length + e = 23
  vertical : ∀ a : F, (pts.filter (fun p => p.1 == a)).length = 6 + residual.count a
  scale : F
  scale_ne : scale ≠ zF
  change : ∀ i, i ≤ 23 → scale *F coeff (shifted c t 24) i =
      coeff (prodLin residual) (23-i)

def AffineData.toChart {c : Nat → F} {t : F} (A : AffineData c t) : ChartData c t where
  pts := A.pts
  e := A.e
  he := A.he
  hc := A.hc
  rs := A.rs
  hnd := A.hnd
  hr := A.hr
  good := projected_good_of_counts A.pts A.e A.rs A.hc A.parallel
  v := prodLin A.residual
  hv := DegLE_mono (DegLE_prodLin A.residual) (by have := A.hrlen; omega)
  vert := projected_vert_exact A.pts A.residual A.vertical
  scale := A.scale
  scale_ne := A.scale_ne
  change_of_chart := A.change 8 (by decide)

/-- Three distinct lines through a point are sent to infinity, zero and one.
    a,b,d encode their excesses. The coefficient c_i belongs to X^(23-i) Y^i. -/
structure PencilData (F : Type) [CharTwoField16 F] (a b d : Nat) where
  c : Nat → F
  ts : List F
  distinct : ts.Nodup
  many : ts.length ≥ 8
  data : ∀ t ∈ ts, Nonempty (AffineData c t)
  atInf : c a ≠ CharTwoField16.zero
  below : ∀ i, i < a → c i = CharTwoField16.zero
  atZero : ∀ i, 23 < i+b → i ≤ 23 → c i = CharTwoField16.zero
  atOne : ∀ j, j < d → coeff (shifted (fun k => c (23-k)) CharTwoField16.one 24) j = CharTwoField16.zero

theorem PencilData.charts {a b d : Nat} (D : PencilData F a b d) : HasCharts D.c := by
  refine ⟨D.ts, D.distinct, D.many, ?_⟩
  intro t ht
  obtain ⟨A⟩ := D.data t ht
  exact ⟨A.toChart⟩

structure FinitePlane (Point Line : Type) extends Plane Point Line where
  points : List Point
  nodup : points.Nodup
  completePts : ∀ p, p ∈ points
  cardinal : points.length = 273
  lineSize : ∀ L, (points.filter (fun p => toPlane.incident p L)).length = 17

variable (G : Plane Point Line)

def HasPencilCoordinates (F : Type) [CharTwoField16 F] : Prop :=
  ∀ (B : List Point), B.Nodup → B.length = 126 → G.Blocks B 7 →
  ∀ P ∈ B, ∀ I O U : Line, G.incident P I = true → G.incident P O = true →
    G.incident P U = true → O ≠ I → U ≠ I → O ≠ U →
    Nonempty (PencilData F (G.excess B 7 I).toNat (G.excess B 7 O).toNat (G.excess B 7 U).toNat)

theorem sumInc_eq (ls : List Line) (f : Line → Int) :
    sumInc 7 (ls.map f) = sumBy ls (fun L => f L + 7) := by
  unfold sumBy
  induction ls with
  | nil => rfl
  | cons l ls ih => simp only [List.map_cons, sumInc, List.sum_cons, ih]

theorem sumPairs_eq (ls : List Line) (f : Line → Int) :
    sumOrderedPairs 7 (ls.map f) = sumBy ls (fun L => (f L + 7) * (f L + 7 - 1)) := by
  unfold sumBy
  induction ls with
  | nil => rfl
  | cons l ls ih => simp only [List.map_cons, sumOrderedPairs, List.sum_cons, ih]

theorem two_other [DecidableEq Line] (P : Point) (I : Line) :
    ∃ O U, G.incident P O = true ∧ G.incident P U = true ∧ O ≠ I ∧ U ≠ I ∧ O ≠ U := by
  have hn : (G.pencil P).Nodup := G.allLines_nodup.sublist List.filter_sublist
  have hl : (G.pencil P).length = 17 := G.pencilSize P
  have hb := length_le_one_add_other I _ hn
  let others := (G.pencil P).filter (fun L => decide (L ≠ I))
  have hl' : 2 ≤ others.length := by unfold others; omega
  have hn' : others.Nodup := hn.sublist List.filter_sublist
  have hmem : ∀ L ∈ others, G.incident P L = true ∧ L ≠ I := by
    intro L h
    obtain ⟨ha,hb'⟩ := List.mem_filter.mp h
    exact ⟨(G.mem_pencil P L).mp ha, of_decide_eq_true hb'⟩
  revert hl' hn' hmem
  generalize others = os
  intro hl' hn' hmem
  match os with
  | [] => simp at hl'
  | [_] => simp at hl'
  | O :: U :: tail =>
    have ho := hmem O (by simp)
    have hu := hmem U (by simp)
    exact ⟨O,U,ho.1,hu.1,ho.2,hu.2,fun he => (List.nodup_cons.mp hn').1 (by simp [he])⟩

variable (S : FinitePlane Point Line)

theorem no_blocker (hcoord : HasPencilCoordinates S.toPlane F) (B : List Point)
    (hB : B.Nodup) (hn : B.length = 126) (hb : S.toPlane.Blocks B 7) : False := by
  classical
  let G := S.toPlane
  let D : Short146.Input F := {
    Point := Point
    Line := Line
    decEqPoint := inferInstance
    decEqLine := inferInstance
    t := 7
    N := B.length
    hN := hn
    allLines := G.allLines
    allLines_nodup := G.allLines_nodup
    allLines_len := G.allLines_len
    inB := fun p => p ∈ B
    onLine := fun p l => G.incident p l = true
    excess := G.excess B 7
    excess_nonneg := fun L _ => G.excess_nonneg hb L
    first_incidence := by
      change sumInc 7 _ = _
      rw [sumInc_eq]
      exact G.first_incidence B 7
    second_incidence := by
      change sumOrderedPairs 7 _ = _
      rw [sumPairs_eq]
      exact G.second_incidence B hB 7
    ptsOfBOn := G.ptsOfBOn B
    ptsOfBOn_mem := fun _ _ => List.mem_filter
    ptsOfBOn_length := by
      intro L _
      unfold Plane.excess Plane.size
      omega
    meetPt := G.meetPt
    meetPt_inB := fun _ _ _ _ ne h₁ h₂ => G.meetPt_inB hB hn hb ne h₁ h₂
    meetPt_on_left := fun L _ K _ ne _ _ => G.meet_left L K ne
    meetPt_on_right := fun L _ K _ ne _ _ => G.meet_right L K ne
    wholeChart := by
      intro I _ hI
      let ps := G.ptsOfBOn S.points I
      have hps : ∀ P, P ∈ ps ↔ G.incident P I = true := by
        intro P
        simp [ps, Plane.ptsOfBOn, S.completePts P]
      have hlen : ps.length = 17 := S.lineSize I
      have h10 : G.excess B 7 I = 10 :=
        G.excess_of_large hB hn hb hI ps (S.nodup.sublist List.filter_sublist) hps hlen
      obtain ⟨P,hP⟩ := List.exists_mem_of_length_pos (l := ps) (by omega)
      have hpi := (hps P).mp hP
      obtain ⟨O,U,ho,hu,hoi,hui,hou⟩ := two_other G P I
      obtain ⟨D⟩ := hcoord B hB hn hb P (G.whole_of_large hB hn hb hI hpi)
          I O U hpi ho hu hoi hui hou
      refine ⟨D.c,D.charts,?_⟩
      have he : (G.excess B 7 I).toNat = 10 := by omega
      rw [← he]
      exact D.atInf
    tripleChart := by
      intro P hP I _ O _ U _ hI hO hU hi ho hu hoi hui hou
      obtain ⟨D⟩ := hcoord B hB hn hb P hP I O U hI hO hU hoi hui hou
      have hi' : (G.excess B 7 I).toNat ≥ 6 := by omega
      have ho' : (G.excess B 7 O).toNat ≥ 5 := by omega
      have hu' : (G.excess B 7 U).toNat ≥ 5 := by omega
      have hle : (G.excess B 7 I).toNat ≤ 23 := by
        have hsz : (G.ptsOfBOn B I).length ≤ 17 := by
          rw [← S.lineSize I]
          apply List.Nodup.length_le_of_subset (hB.sublist List.filter_sublist)
          intro p hp
          exact List.mem_filter.mpr ⟨S.completePts p,(List.mem_filter.mp hp).2⟩
        unfold Plane.excess Plane.size
        omega
      change PencilData F (G.excess B 7 I).toNat (G.excess B 7 O).toNat (G.excess B 7 U).toNat at D
      exact ⟨D.c,D.charts,⟨_,hle,D.atInf⟩,fun i h => D.below i (by omega),
        fun i h h' => D.atZero i (by omega) h',fun j h => D.atOne j (by omega)⟩
  }
  exact D.contradiction_146 rfl

/-- Arc statement with one geometric hypothesis. -/
theorem arc_length_le_146 (hcoord : HasPencilCoordinates S.toPlane F)
    (A : List Point) (hA : A.Nodup)
    (harc : ∀ L, (S.toPlane.ptsOfBOn A L).length ≤ 10) :
    A.length ≤ 146 := by
  classical
  by_cases hh : A.length ≤ 146
  · exact hh
  let T := A.take 147
  have ht : T.length = 147 := by simp [T, List.length_take]; omega
  have htn : T.Nodup := hA.sublist (List.take_sublist _ _)
  let p : Point → Bool := fun x => decide (x ∈ T)
  let B := S.points.filter (fun x => !p x)
  have hbn : B.Nodup := S.nodup.sublist List.filter_sublist
  have hte : (S.points.filter p).length = T.length := by
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (S.nodup.sublist List.filter_sublist)
      intro x hx
      exact of_decide_eq_true (List.mem_filter.mp hx).2
    · apply List.Nodup.length_le_of_subset htn
      intro x hx
      exact List.mem_filter.mpr ⟨S.completePts x,decide_eq_true hx⟩
  have hbl : B.length = 126 := by
    have hlen := length_filter_add_not p S.points
    unfold B
    have := S.cardinal
    omega
  have hblock : S.toPlane.Blocks B 7 := by
    intro L
    let r : Point → Bool := fun x => S.incident x L
    have hlen := length_filter_add_not p (S.points.filter r)
    have h17 : (S.points.filter r).length = 17 := S.lineSize L
    have hsmall : ((S.points.filter r).filter p).length ≤ 10 := by
      apply Nat.le_trans _ (harc L)
      apply List.Nodup.length_le_of_subset ((S.nodup.sublist List.filter_sublist).sublist List.filter_sublist)
      intro x hx
      obtain ⟨hl,ht'⟩ := List.mem_filter.mp hx
      have hxt : x ∈ T := of_decide_eq_true ht'
      exact List.mem_filter.mpr ⟨List.mem_of_mem_take hxt, (List.mem_filter.mp hl).2⟩
    have hsame : S.toPlane.ptsOfBOn B L = (S.points.filter r).filter (fun x => !p x) := by
      unfold Plane.ptsOfBOn B
      rw [List.filter_filter, List.filter_filter]
      apply List.filter_congr
      intro x _
      exact Bool.and_comm _ _
    rw [hsame]
    omega
  exact False.elim (no_blocker S hcoord B hbn hbl hblock)

end PlaneBound
#print axioms PlaneBound.no_blocker
#print axioms PlaneBound.arc_length_le_146
