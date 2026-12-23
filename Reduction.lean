import Algebra
import Count

/-!
# Reduction of the 146 upper bound to affine chart data and incidences
This uses the shorter proof, without the older ban on two lines of
excess seven or on four concurrent lines of excess five. The declarations
in Input list the hypotheses remaining to be supplied by the actual plane.
-/

open Arc146Proof Arc146Counting
namespace Short146

structure Input (F : Type) [CharTwoField16 F] where
  Point : Type
  Line : Type
  decEqPoint : DecidableEq Point
  decEqLine : DecidableEq Line
  t : Nat
  N : Nat
  hN : N = 17 * t + 7
  allLines : List Line
  allLines_nodup : allLines.Nodup
  allLines_len : allLines.length = 273
  inB : Point → Prop
  onLine : Point → Line → Prop
  excess : Line → Int
  excess_nonneg : ∀ L ∈ allLines, 0 ≤ excess L
  /-- First incidence count: `∑_L |L ∩ B| = 17 * N`. -/
  first_incidence : sumInc (t : Int) (allLines.map excess) = 17 * (N : Int)
  /-- Second (ordered-pair) incidence count: `∑_L |L ∩ B|(|L ∩ B| - 1) = N(N - 1)`. -/
  second_incidence :
    sumOrderedPairs (t : Int) (allLines.map excess) = (N : Int) * ((N : Int) - 1)
  /-- Points of `B` lying on a given line `L`. -/
  ptsOfBOn : Line → List Point
  ptsOfBOn_mem : ∀ L P, P ∈ ptsOfBOn L ↔ inB P ∧ onLine P L
  ptsOfBOn_length : ∀ L ∈ allLines,
    (ptsOfBOn L).length = (excess L + (t : Int)).toNat
  /-- Intersection point of two distinct lines of excess ≥ 5 (necessarily in `B`). -/
  meetPt : Line → Line → Point
  meetPt_inB : ∀ L₁ ∈ allLines, ∀ L₂ ∈ allLines,
    L₁ ≠ L₂ → excess L₁ ≥ 5 → excess L₂ ≥ 5 → inB (meetPt L₁ L₂)
  meetPt_on_left : ∀ L₁ ∈ allLines, ∀ L₂ ∈ allLines,
    L₁ ≠ L₂ → excess L₁ ≥ 5 → excess L₂ ≥ 5 → onLine (meetPt L₁ L₂) L₁
  meetPt_on_right : ∀ L₁ ∈ allLines, ∀ L₂ ∈ allLines,
    L₁ ≠ L₂ → excess L₁ ≥ 5 → excess L₂ ≥ 5 → onLine (meetPt L₁ L₂) L₂

  /-- A line of excess above seven is a whole line. When placed at infinity
      in a pencil at one of its points, the first nonzero index is ten. -/
  wholeChart : ∀ L ∈ allLines, 7 < excess L →
      ∃ c : Nat → F, HasCharts c ∧ c 10 ≠ CharTwoField16.zero
  /-- A triple would give the chart data and the three root multiplicities. -/
  tripleChart : ∀ P, inB P →
    ∀ L₀ ∈ allLines, ∀ L₁ ∈ allLines, ∀ L₂ ∈ allLines,
    onLine P L₀ → onLine P L₁ → onLine P L₂ →
    excess L₀ ≥ 6 → excess L₁ ≥ 5 → excess L₂ ≥ 5 →
    L₁ ≠ L₀ → L₂ ≠ L₀ → L₁ ≠ L₂ → ∃ c : Nat → F, TripleData c

namespace Input

variable {F : Type} [CharTwoField16 F]
attribute [local instance] Input.decEqPoint Input.decEqLine

theorem excess_le_seven (G : Input F) (L : G.Line) (hL : L ∈ G.allLines) : G.excess L ≤ 7 := by
  by_cases h : 7 < G.excess L
  · obtain ⟨c,hc,hne⟩ := G.wholeChart L hL h
    exact False.elim (hne (charts_gap hc 10 (by omega) (by omega)))
  · omega

theorem at_most_one_other_large_at_67 (G : Input F) (P : G.Point) (hP : G.inB P)
    (L₀ : G.Line) (h₀ : L₀ ∈ G.allLines) (L₁ : G.Line) (h₁ : L₁ ∈ G.allLines)
    (L₂ : G.Line) (h₂ : L₂ ∈ G.allLines)
    (ho₀ : G.onLine P L₀) (ho₁ : G.onLine P L₁) (ho₂ : G.onLine P L₂)
    (he₀ : G.excess L₀ ≥ 6) (he₁ : G.excess L₁ ≥ 5) (he₂ : G.excess L₂ ≥ 5)
    (hne₁ : L₁ ≠ L₀) (hne₂ : L₂ ≠ L₀) : L₁ = L₂ := by
  by_cases h : L₁ = L₂
  · exact h
  obtain ⟨c,hc⟩ := G.tripleChart P hP L₀ h₀ L₁ h₁ L₂ h₂ ho₀ ho₁ ho₂ he₀ he₁ he₂ hne₁ hne₂ h
  exact False.elim (impossible_triple c hc)

def es (G : Input F) : List Int := G.allLines.map G.excess

def c5 (G : Input F) : Nat := countEq 5 G.es
def c6 (G : Input F) : Nat := countEq 6 G.es
def c7 (G : Input F) : Nat := countEq 7 G.es

def largeLines (G : Input F) : List G.Line :=
  G.allLines.filter (fun L => decide (G.excess L ≥ 5))

theorem largeLines_length (G : Input F) :
    G.largeLines.length = G.c5 + G.c6 + G.c7 :=
  filter_large_length_eq_counts G.excess G.allLines G.excess_le_seven

theorem delta_le_counts_G (G : Input F) :
    delta G.es ≤ 5 * (G.c5 : Int) + 12 * (G.c6 : Int) + 21 * (G.c7 : Int) := by
  apply delta_le_counts
  · intro e he
    rcases List.mem_map.mp he with ⟨L, hL, rfl⟩
    exact G.excess_nonneg L hL
  · intro e he
    rcases List.mem_map.mp he with ⟨L, hL, rfl⟩
    exact G.excess_le_seven L hL

/-- If a 6-line or 7-line `L₀` exists, then at most `t + 8` lines have excess ≥ 5. -/
theorem large_le_of_6_or_7 (G : Input F) (L₀ : G.Line)
    (hL₀ : L₀ ∈ G.allLines) (he₀ : G.excess L₀ ≥ 6) :
    G.c5 + G.c6 + G.c7 ≤ G.t + 8 := by
  rw [← G.largeLines_length]
  have hnd : G.largeLines.Nodup := filter_nodup _ G.allLines_nodup
  have hsplit := length_le_one_add_other L₀ G.largeLines hnd
  let other := G.largeLines.filter (fun L => decide (L ≠ L₀))
  have hother : other.length ≤ 1 * (G.ptsOfBOn L₀).length := by
    apply length_le_mul_of_fiber_le 1 other (G.ptsOfBOn L₀) (fun L => G.meetPt L₀ L)
    · intro L hL
      have hL' := List.mem_filter.mp hL
      have hL_large := List.mem_filter.mp hL'.1
      have hne : L₀ ≠ L := Ne.symm (by simpa using hL'.2)
      have heL : G.excess L ≥ 5 := by simpa using hL_large.2
      exact (G.ptsOfBOn_mem L₀ (G.meetPt L₀ L)).mpr
        ⟨G.meetPt_inB L₀ hL₀ L hL_large.1 hne (by omega) heL,
         G.meetPt_on_left L₀ hL₀ L hL_large.1 hne (by omega) heL⟩
    · intro P hP
      have hP_info := (G.ptsOfBOn_mem L₀ P).mp hP
      apply length_le_one_of_nodup_all_eq _ (filter_nodup _ (filter_nodup _ hnd))
      intro L₁ h₁ L₂ h₂
      have hf₁ := List.mem_filter.mp h₁
      have hf₂ := List.mem_filter.mp h₂
      have ho₁ := List.mem_filter.mp hf₁.1
      have ho₂ := List.mem_filter.mp hf₂.1
      have hl₁ := List.mem_filter.mp ho₁.1
      have hl₂ := List.mem_filter.mp ho₂.1
      have hm₁ : G.meetPt L₀ L₁ = P := by simpa using hf₁.2
      have hm₂ : G.meetPt L₀ L₂ = P := by simpa using hf₂.2
      have hne₁ : L₁ ≠ L₀ := by simpa using ho₁.2
      have hne₂ : L₂ ≠ L₀ := by simpa using ho₂.2
      have he₁ : G.excess L₁ ≥ 5 := by simpa using hl₁.2
      have he₂ : G.excess L₂ ≥ 5 := by simpa using hl₂.2
      have hon₁ : G.onLine P L₁ := by
        rw [← hm₁]
        exact G.meetPt_on_right L₀ hL₀ L₁ hl₁.1 hne₁.symm (by omega) he₁
      have hon₂ : G.onLine P L₂ := by
        rw [← hm₂]
        exact G.meetPt_on_right L₀ hL₀ L₂ hl₂.1 hne₂.symm (by omega) he₂
      exact G.at_most_one_other_large_at_67 P hP_info.1
        L₀ hL₀ L₁ hl₁.1 L₂ hl₂.1 hP_info.2 hon₁ hon₂ he₀ he₁ he₂ hne₁ hne₂
  have hpts_len : (G.ptsOfBOn L₀).length ≤ G.t + 7 := by
    rw [G.ptsOfBOn_length L₀ hL₀]
    have h7 : G.excess L₀ ≤ 7 := G.excess_le_seven L₀ hL₀
    omega
  unfold other at hother; omega

theorem delta_eq_357_of_t7 (G : Input F) (ht : G.t = 7) :
    delta G.es = 357 := by
  have hN126 : G.N = 126 := by have := G.hN; omega
  have hLen : G.es.length = 273 := by simp [es, G.allLines_len]
  have hInc : sumInc 7 G.es = 17 * 126 := by
    have h := G.first_incidence
    rw [ht, hN126] at h
    exact h
  have hPairs : sumOrderedPairs 7 G.es = 126 * (126 - 1) := by
    have h := G.second_incidence
    rw [ht, hN126] at h
    exact h
  exact delta_eq_357_t7 G.es hLen hInc hPairs


/-- Without a line of excess six or more, every contribution to Δ is at most e. -/
theorem small_case (es : List Int) (h : ∀ e ∈ es, 0 ≤ e ∧ e ≤ 5) :
    delta es + 7 * (es.length : Int) ≤ sumInc 7 es := by
  induction es with
  | nil => simp [delta, sumInc]
  | cons e es ih =>
    have he := h e (by simp)
    have ht := ih (fun x hx => h x (by simp [hx]))
    have hpt : e * (e-4) ≤ e := by
      have hh : e=0 ∨ e=1 ∨ e=2 ∨ e=3 ∨ e=4 ∨ e=5 := by omega
      rcases hh with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    simp only [delta, sumInc, List.length_cons, Int.natCast_add, Int.natCast_one]
    omega

theorem contradiction_146 (G : Input F) (ht : G.t = 7) : False := by
  have hΔ := G.delta_eq_357_of_t7 ht
  by_cases h : ∃ L ∈ G.allLines, G.excess L ≥ 6
  · obtain ⟨L, hL, he⟩ := h
    have hc := G.large_le_of_6_or_7 L hL he
    have hle := G.delta_le_counts_G
    omega
  · have hsmall : ∀ e ∈ G.es, 0 ≤ e ∧ e ≤ 5 := by
      intro e he
      rcases List.mem_map.mp he with ⟨L,hL,rfl⟩
      have hx : ¬ G.excess L ≥ 6 := fun h6 => h ⟨L,hL,h6⟩
      exact ⟨G.excess_nonneg L hL, by omega⟩
    have hle := small_case G.es hsmall
    have hN126 : G.N = 126 := by have := G.hN; omega
    have hLen : G.es.length = 273 := by simp [es, G.allLines_len]
    have hInc : sumInc 7 G.es = 17 * 126 := by
      have hh := G.first_incidence
      rw [ht, hN126] at hh
      exact hh
    omega

end Input
end Short146

#print axioms Short146.Input.contradiction_146
