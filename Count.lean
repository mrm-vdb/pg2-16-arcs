import Std

/-!
# Final Counting Obstruction for the 146-Point Upper Bound in PG(2, 16)

This file formalizes the complete final counting obstruction from the proof that
`m_10(2, 16) ≤ 146` (equivalently, no set `B` of `N = 17*7 + 7 = 126` points
in `PG(2, 16)` meets every line in at least `7` points). It also derives the
exact same counting obstruction for `t = 8` (`N = 143`, `m_9(2, 16) ≤ 129`) and
`t = 6` (`N = 109`, sixfold blocking sets).

## Exact Proof Boundary

### Assumed (Abstract Geometry & Local Pencil Inputs)
The structure `CountingGeometry` packages the exact inputs taken from the
geometry of `PG(2, 16)` and the polynomial/pencil classification sections:
1. Finite line list `allLines` with `allLines.Nodup` and `allLines.length = 273`.
2. Block size `N` and parameter `t` with `N = 17 * t + 7`.
3. Excess function `excess : Line → Int` with `0 ≤ excess L ≤ 7` for all lines.
4. First incidence count: `∑_L (excess L + t) = 17 * N`.
5. Ordered-pair (second) incidence count: `∑_L (excess L + t)(excess L + t - 1) = N * (N - 1)`.
6. For each line `L`, a list `ptsOfBOn L` representing `L ∩ B`, of length `excess L + t`.
7. Pair-incidence of large lines (excess ≥ 5): any two distinct large lines
   meet at a point `meetPt L₁ L₂ ∈ B` lying on both.
8. Local pencil restrictions at points `P ∈ B` (from the `F = X^16 A + Y^16 C`
   classification):
   - `no_two_7_at_B`: no two distinct 7-lines meet in `B`.
   - `at_most_one_other_large_at_67`: through any `P ∈ B` on a 6-line or 7-line,
     there is at most one other line of excess ≥ 5.
   - `at_most_three_large_at_B`: through any `P ∈ B`, there are at most three
     lines of excess ≥ 5.

### Proved Here (Standard Lean Axioms Only, Zero `sorry`, Zero `admit`)
- The exact algebraic identity
  `Δ = ∑_L e_L(e_L - 4) = ∑_L (e_L + t)^2 - (2t + 4) ∑_L (e_L + t) + (t^2 + 4t) * |L|`.
- Derivation of `Δ = N(N - 1) + 17N - (2t + 4)(17N) + 273(t^2 + 4t)` from the
  line count, first incidence count, and second incidence count.
- Exact evaluations: `Δ = 357` for `t = 7, N = 126` (and `t = 6, N = 109`),
  and `Δ = 325` for `t = 8, N = 143`.
- Bounding `Δ` above by the excess-value counts `5*c5 + 12*c6 + 21*c7`.
- Proving the high line count bounds directly from the pair-incidence and local
  pencil restrictions via list fiber-counting lemmas:
  - `c7 ≤ 1`.
  - If a 6-line or 7-line exists, `c5 + c6 + c7 ≤ t + 8`, hence `Δ ≤ 12*t + 105`.
  - If no 6- or 7-line exists and a 5-line exists, `c5 ≤ 1 + 2*(t + 5)`, hence
    `Δ ≤ 10*t + 55`.
  - If no line of excess ≥ 5 exists, `Δ ≤ 0`.
- Contradiction (`False`) for `t = 7` (`146`-point bound), `t = 8` (`129`-point
  bound), and `t = 6` (`109`-point blocking set bound).
-/

namespace Arc146Counting

/-! ### 1. List Sums, Excess Counts, and Algebraic `Δ` Identity -/

def sumInt : List Int → Int
  | [] => 0
  | x :: xs => x + sumInt xs

def sumInc (t : Int) : List Int → Int
  | [] => 0
  | e :: es => (e + t) + sumInc t es

def sumIncSq (t : Int) : List Int → Int
  | [] => 0
  | e :: es => (e + t) * (e + t) + sumIncSq t es

def sumOrderedPairs (t : Int) : List Int → Int
  | [] => 0
  | e :: es => (e + t) * (e + t - 1) + sumOrderedPairs t es

def delta : List Int → Int
  | [] => 0
  | e :: es => e * (e - 4) + delta es

def deltaPos : List Int → Int
  | [] => 0
  | e :: es => (if e ≥ 5 then e * (e - 4) else 0) + deltaPos es

def countEq (k : Int) : List Int → Nat
  | [] => 0
  | e :: es => (if e = k then 1 else 0) + countEq k es

private theorem two_mul_eq (x : Int) : 2 * x = x + x := by omega

theorem delta_point_id (t e : Int) :
    e * (e - 4) =
      (e + t) * (e + t) - (2 * t + 4) * (e + t) + (t * t + 4 * t) := by
  have h1 : e * (e - 4) = e * e - 4 * e := by
    rw [Int.mul_sub, Int.mul_comm e 4]
  have h2 : (e + t) * (e + t) = e * e + (e * t + e * t) + t * t := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm t e]
    omega
  have h3 : (2 * t + 4) * (e + t) =
      (e * t + e * t) + (t * t + t * t) + 4 * e + 4 * t := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, two_mul_eq t,
        Int.add_mul, Int.add_mul, Int.mul_comm t e]
    omega
  omega

theorem inc_sq_point_id (t e : Int) :
    (e + t) * (e + t) = (e + t) * (e + t - 1) + (e + t) := by
  have h : (e + t) * (e + t - 1) = (e + t) * (e + t) - (e + t) := by
    rw [Int.mul_sub, Int.mul_one]
  omega

theorem sumIncSq_eq_pairs_add_inc (t : Int) : ∀ es : List Int,
    sumIncSq t es = sumOrderedPairs t es + sumInc t es
  | [] => by simp [sumIncSq, sumOrderedPairs, sumInc]
  | e :: es => by
    have ih := sumIncSq_eq_pairs_add_inc t es
    have hp := inc_sq_point_id t e
    simp only [sumIncSq, sumOrderedPairs, sumInc]
    omega

theorem delta_identity (t : Int) : ∀ es : List Int,
    delta es =
      sumIncSq t es - (2 * t + 4) * sumInc t es +
        (t * t + 4 * t) * (es.length : Int)
  | [] => by simp [delta, sumIncSq, sumInc]
  | e :: es => by
    have ih := delta_identity t es
    have hp := delta_point_id t e
    have hmul1 : (2 * t + 4) * ((e + t) + sumInc t es) =
        (2 * t + 4) * (e + t) + (2 * t + 4) * sumInc t es :=
      Int.mul_add _ _ _
    have hmul2 : (t * t + 4 * t) * ((es.length + 1 : Nat) : Int) =
        (t * t + 4 * t) * (es.length : Int) + (t * t + 4 * t) := by
      have hcast : ((es.length + 1 : Nat) : Int) = (es.length : Int) + 1 := by omega
      rw [hcast, Int.mul_add, Int.mul_one]
    simp only [delta, sumIncSq, sumInc, List.length_cons]
    omega

theorem delta_eq_from_incidences (t N : Int) (es : List Int)
    (hLen : es.length = 273)
    (hInc : sumInc t es = 17 * N)
    (hPairs : sumOrderedPairs t es = N * (N - 1)) :
    delta es =
      N * (N - 1) + 17 * N - (2 * t + 4) * (17 * N) + (t * t + 4 * t) * 273 := by
  rw [delta_identity t es, sumIncSq_eq_pairs_add_inc t es, hPairs, hInc, hLen]
  rfl

theorem delta_eq_357_t7 (es : List Int)
    (hLen : es.length = 273)
    (hInc : sumInc 7 es = 17 * 126)
    (hPairs : sumOrderedPairs 7 es = 126 * (126 - 1)) :
    delta es = 357 := by
  have h := delta_eq_from_incidences 7 126 es hLen hInc hPairs
  omega

theorem delta_eq_325_t8 (es : List Int)
    (hLen : es.length = 273)
    (hInc : sumInc 8 es = 17 * 143)
    (hPairs : sumOrderedPairs 8 es = 143 * (143 - 1)) :
    delta es = 325 := by
  have h := delta_eq_from_incidences 8 143 es hLen hInc hPairs
  omega

theorem delta_eq_357_t6 (es : List Int)
    (hLen : es.length = 273)
    (hInc : sumInc 6 es = 17 * 109)
    (hPairs : sumOrderedPairs 6 es = 109 * (109 - 1)) :
    delta es = 357 := by
  have h := delta_eq_from_incidences 6 109 es hLen hInc hPairs
  omega

/-! ### 2. Upper-Bounding `Δ` by Excess Value Counts `c5, c6, c7` -/

private theorem mul_sub4_nonpos_of_0_4 (e : Int) (h0 : 0 ≤ e) (h4 : e ≤ 4) :
    e * (e - 4) ≤ 0 := by
  have hcases : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl <;> decide

theorem delta_le_deltaPos : ∀ es : List Int,
    (∀ e ∈ es, 0 ≤ e) → delta es ≤ deltaPos es
  | [], _ => by simp [delta, deltaPos]
  | e :: es, hpos => by
    have he : 0 ≤ e := hpos e (by simp)
    have ih := delta_le_deltaPos es (fun x hx => hpos x (by simp [hx]))
    simp only [delta, deltaPos]
    by_cases h5 : e ≥ 5
    · simp only [h5, ↓reduceIte]
      omega
    · simp only [h5, ↓reduceIte]
      have hnp : e * (e - 4) ≤ 0 := mul_sub4_nonpos_of_0_4 e he (by omega)
      omega

theorem deltaPos_eq_counts : ∀ es : List Int,
    (∀ e ∈ es, e ≤ 7) →
    deltaPos es =
      5 * (countEq 5 es : Int) + 12 * (countEq 6 es : Int) + 21 * (countEq 7 es : Int)
  | [], _ => by simp [deltaPos, countEq]
  | e :: es, hle => by
    have he : e ≤ 7 := hle e (by simp)
    have ih := deltaPos_eq_counts es (fun x hx => hle x (by simp [hx]))
    simp only [deltaPos, countEq]
    by_cases h5 : e ≥ 5
    · have hcases : e = 5 ∨ e = 6 ∨ e = 7 := by omega
      rcases hcases with rfl | rfl | rfl <;> (simp; omega)
    · have hne5 : e ≠ 5 := by omega
      have hne6 : e ≠ 6 := by omega
      have hne7 : e ≠ 7 := by omega
      simp only [h5, hne5, hne6, hne7, ↓reduceIte]
      omega

theorem delta_le_counts (es : List Int)
    (h0 : ∀ e ∈ es, 0 ≤ e) (h7 : ∀ e ∈ es, e ≤ 7) :
    delta es ≤
      5 * (countEq 5 es : Int) + 12 * (countEq 6 es : Int) + 21 * (countEq 7 es : Int) := by
  have h1 := delta_le_deltaPos es h0
  have h2 := deltaPos_eq_counts es h7
  omega

theorem countEq_map_eq_filter_length {α : Type} (f : α → Int) (k : Int) :
    ∀ xs : List α, countEq k (xs.map f) = (xs.filter (fun x => decide (f x = k))).length
  | [] => by simp [countEq]
  | x :: xs => by
    have ih := countEq_map_eq_filter_length f k xs
    simp only [List.map_cons, countEq, List.filter_cons]
    by_cases h : f x = k
    · simp [h, ih]
      omega
    · simp [h, ih]

theorem filter_large_length_eq_counts {α : Type} (f : α → Int) :
    ∀ xs : List α, (∀ x ∈ xs, f x ≤ 7) →
    (xs.filter (fun x => decide (f x ≥ 5))).length =
      countEq 5 (xs.map f) + countEq 6 (xs.map f) + countEq 7 (xs.map f)
  | [], _ => by simp [countEq]
  | x :: xs, h7 => by
    have hx : f x ≤ 7 := h7 x (by simp)
    have ih := filter_large_length_eq_counts f xs (fun y hy => h7 y (by simp [hy]))
    simp only [List.filter_cons, List.map_cons, countEq]
    by_cases h5 : f x ≥ 5
    · have hcases : f x = 5 ∨ f x = 6 ∨ f x = 7 := by omega
      rcases hcases with h | h | h <;> (simp [h, ge_iff_le] at ih ⊢; omega)
    · have hne5 : f x ≠ 5 := by omega
      have hne6 : f x ≠ 6 := by omega
      have hne7 : f x ≠ 7 := by omega
      simp [h5, hne5, hne6, hne7]
      omega

/-! ### 3. Elementary List Counting & Fiber Lemmas -/

theorem length_filter_add_not {α : Type} (p : α → Bool) :
    ∀ xs : List α,
      (xs.filter p).length + (xs.filter (fun x => !p x)).length = xs.length
  | [] => by simp
  | x :: xs => by
    have ih := length_filter_add_not p xs
    cases hp : p x <;> simp [hp] <;> omega

theorem filter_sublist_length_le {α : Type} (p q : α → Bool) :
    ∀ xs : List α, ((xs.filter p).filter q).length ≤ (xs.filter q).length
  | [] => by simp
  | x :: xs => by
    have ih := filter_sublist_length_le p q xs
    cases hp : p x <;> cases hq : q x <;> simp [hp, hq] at ih ⊢ <;> omega

theorem length_le_mul_of_fiber_le {α β : Type} [DecidableEq β] (k : Nat)
    (xs : List α) (ys : List β) (f : α → β)
    (hmem : ∀ x ∈ xs, f x ∈ ys)
    (hfib : ∀ y ∈ ys, (xs.filter (fun x => decide (f x = y))).length ≤ k) :
    xs.length ≤ k * ys.length := by
  induction ys generalizing xs with
  | nil =>
    cases xs with
    | nil => simp
    | cons x _ => exact False.elim (by simpa using hmem x (by simp))
  | cons y ys ih =>
    let p : α → Bool := fun x => decide (f x = y)
    let miss : List α := xs.filter (fun x => !p x)
    have hsplit : (xs.filter p).length + miss.length = xs.length :=
      length_filter_add_not p xs
    have hhit : (xs.filter p).length ≤ k := hfib y (by simp)
    have hmem' : ∀ x ∈ miss, f x ∈ ys := by
      intro x hx
      have hx' := List.mem_filter.mp hx
      have hne : f x ≠ y := by
        intro heq
        simp [p, heq] at hx'
      have hxy := hmem x hx'.1
      simp only [List.mem_cons] at hxy
      exact hxy.resolve_left hne
    have hfib' : ∀ y' ∈ ys, (miss.filter (fun x => decide (f x = y'))).length ≤ k := by
      intro y' hy'
      have hsub := filter_sublist_length_le (fun x => !p x) (fun x => decide (f x = y')) xs
      have hle := hfib y' (by simp [hy'])
      exact Nat.le_trans hsub hle
    have hmiss : miss.length ≤ k * ys.length := ih miss hmem' hfib'
    simp only [List.length_cons]
    have hmul : k * (ys.length + 1) = k * ys.length + k := Nat.mul_succ k ys.length
    omega

theorem length_le_one_of_nodup_all_eq {α : Type} :
    ∀ xs : List α, xs.Nodup → (∀ a ∈ xs, ∀ b ∈ xs, a = b) → xs.length ≤ 1
  | [], _, _ => by simp
  | [_], _, _ => by simp
  | a :: b :: rest, hnd, heq => by
    have hab : a = b := heq a (by simp) b (by simp)
    have hnot : a ∉ b :: rest := (List.nodup_cons.mp hnd).1
    exact False.elim (hnot (by simp [hab]))

theorem length_le_two_of_nodup_three {α : Type} :
    ∀ xs : List α, xs.Nodup →
      (∀ a ∈ xs, ∀ b ∈ xs, ∀ c ∈ xs, a = b ∨ a = c ∨ b = c) →
      xs.length ≤ 2
  | [], _, _ => by simp
  | [_], _, _ => by simp
  | [_, _], _, _ => by simp
  | a :: b :: c :: rest, hnd, h3 => by
    have hnd1 := List.nodup_cons.mp hnd
    have hnd2 := List.nodup_cons.mp hnd1.2
    have hcases := h3 a (by simp) b (by simp) c (by simp)
    rcases hcases with rfl | rfl | rfl
    · exact False.elim (hnd1.1 (by simp))
    · exact False.elim (hnd1.1 (by simp))
    · exact False.elim (hnd2.1 (by simp))

theorem exists_mem_of_filter_pos {α : Type} (p : α → Bool) (xs : List α)
    (h : (xs.filter p).length ≥ 1) : ∃ x ∈ xs, p x = true := by
  cases hf : xs.filter p with
  | nil => simp [hf] at h
  | cons x _ =>
    have hx : x ∈ xs.filter p := by simp [hf]
    exact ⟨x, (List.mem_filter.mp hx).1, (List.mem_filter.mp hx).2⟩

theorem filter_nodup {α : Type} (p : α → Bool) {xs : List α} (hnd : xs.Nodup) :
    (xs.filter p).Nodup :=
  hnd.filter p

theorem length_le_one_add_other {α : Type} [DecidableEq α]
    (L₀ : α) (xs : List α) (hnd : xs.Nodup) :
    xs.length ≤ 1 + (xs.filter (fun x => decide (x ≠ L₀))).length := by
  let p : α → Bool := fun x => decide (x = L₀)
  have hsplit : (xs.filter p).length + (xs.filter (fun x => !p x)).length = xs.length :=
    length_filter_add_not p xs
  have hsingle : (xs.filter p).length ≤ 1 := by
    apply length_le_one_of_nodup_all_eq _ (filter_nodup p hnd)
    intro a ha b hb
    have ha' : a = L₀ := by simpa [p] using (List.mem_filter.mp ha).2
    have hb' : b = L₀ := by simpa [p] using (List.mem_filter.mp hb).2
    exact ha'.trans hb'.symm
  have heq : xs.filter (fun x => !p x) = xs.filter (fun x => decide (x ≠ L₀)) := by
    apply List.filter_congr
    intro x _
    by_cases hx : x = L₀ <;> simp [p, hx]
  rw [heq] at hsplit; omega

/-! ### 4. Abstract Geometry & Local Pencil Input Structure -/

structure CountingGeometry where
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
  excess_le_seven : ∀ L ∈ allLines, excess L ≤ 7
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
  /-- Local pencil fact 1: no two distinct 7-lines meet in `B`. -/
  no_two_7_at_B : ∀ P, inB P → ∀ L₁ ∈ allLines, ∀ L₂ ∈ allLines,
    L₁ ≠ L₂ → onLine P L₁ → onLine P L₂ → excess L₁ = 7 → excess L₂ = 7 → False
  /-- Local pencil fact 2: at a point of `B` on a 6-line or 7-line, there is at
      most one other line of excess ≥ 5. -/
  at_most_one_other_large_at_67 : ∀ P, inB P →
    ∀ L₀ ∈ allLines, ∀ L₁ ∈ allLines, ∀ L₂ ∈ allLines,
    onLine P L₀ → onLine P L₁ → onLine P L₂ →
    excess L₀ ≥ 6 → excess L₁ ≥ 5 → excess L₂ ≥ 5 →
    L₁ ≠ L₀ → L₂ ≠ L₀ → L₁ = L₂
  /-- Local pencil fact 3: at any point of `B`, there are at most three lines
      of excess ≥ 5. -/
  at_most_three_large_at_B : ∀ P, inB P →
    ∀ L₀ ∈ allLines, ∀ L₁ ∈ allLines, ∀ L₂ ∈ allLines, ∀ L₃ ∈ allLines,
    onLine P L₀ → onLine P L₁ → onLine P L₂ → onLine P L₃ →
    excess L₀ ≥ 5 → excess L₁ ≥ 5 → excess L₂ ≥ 5 → excess L₃ ≥ 5 →
    L₁ ≠ L₀ → L₂ ≠ L₀ → L₃ ≠ L₀ →
    L₁ = L₂ ∨ L₁ = L₃ ∨ L₂ = L₃

namespace CountingGeometry

attribute [local instance] CountingGeometry.decEqPoint CountingGeometry.decEqLine

def es (G : CountingGeometry) : List Int := G.allLines.map G.excess

def c5 (G : CountingGeometry) : Nat := countEq 5 G.es
def c6 (G : CountingGeometry) : Nat := countEq 6 G.es
def c7 (G : CountingGeometry) : Nat := countEq 7 G.es

def largeLines (G : CountingGeometry) : List G.Line :=
  G.allLines.filter (fun L => decide (G.excess L ≥ 5))

theorem largeLines_length (G : CountingGeometry) :
    G.largeLines.length = G.c5 + G.c6 + G.c7 :=
  filter_large_length_eq_counts G.excess G.allLines G.excess_le_seven

theorem delta_le_counts_G (G : CountingGeometry) :
    delta G.es ≤ 5 * (G.c5 : Int) + 12 * (G.c6 : Int) + 21 * (G.c7 : Int) := by
  apply delta_le_counts
  · intro e he
    rcases List.mem_map.mp he with ⟨L, hL, rfl⟩
    exact G.excess_nonneg L hL
  · intro e he
    rcases List.mem_map.mp he with ⟨L, hL, rfl⟩
    exact G.excess_le_seven L hL

/-- At most one 7-line exists. -/
theorem c7_le_one (G : CountingGeometry) : G.c7 ≤ 1 := by
  rw [c7, es, countEq_map_eq_filter_length]
  apply length_le_one_of_nodup_all_eq _ (filter_nodup _ G.allLines_nodup)
  intro L₁ h₁ L₂ h₂
  have hm₁ := List.mem_filter.mp h₁
  have hm₂ := List.mem_filter.mp h₂
  have he₁ : G.excess L₁ = 7 := by simpa using hm₁.2
  have he₂ : G.excess L₂ = 7 := by simpa using hm₂.2
  by_cases hne : L₁ = L₂
  · exact hne
  · have hP := G.meetPt_inB L₁ hm₁.1 L₂ hm₂.1 hne (by omega) (by omega)
    have ho₁ := G.meetPt_on_left L₁ hm₁.1 L₂ hm₂.1 hne (by omega) (by omega)
    have ho₂ := G.meetPt_on_right L₁ hm₁.1 L₂ hm₂.1 hne (by omega) (by omega)
    exact False.elim (G.no_two_7_at_B (G.meetPt L₁ L₂) hP L₁ hm₁.1 L₂ hm₂.1 hne ho₁ ho₂ he₁ he₂)

/-- If a 6-line or 7-line `L₀` exists, then at most `t + 8` lines have excess ≥ 5. -/
theorem large_le_of_6_or_7 (G : CountingGeometry) (L₀ : G.Line)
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

/-- If no 6-line or 7-line exists and a 5-line `L₀` exists, then at most
    `1 + 2*(t + 5)` lines have excess ≥ 5. -/
theorem large_le_of_only_5 (G : CountingGeometry) (L₀ : G.Line)
    (hL₀ : L₀ ∈ G.allLines) (he₀ : G.excess L₀ = 5) :
    G.c5 + G.c6 + G.c7 ≤ 1 + 2 * (G.t + 5) := by
  rw [← G.largeLines_length]
  have hnd : G.largeLines.Nodup := filter_nodup _ G.allLines_nodup
  have hsplit := length_le_one_add_other L₀ G.largeLines hnd
  let other := G.largeLines.filter (fun L => decide (L ≠ L₀))
  have hother : other.length ≤ 2 * (G.ptsOfBOn L₀).length := by
    apply length_le_mul_of_fiber_le 2 other (G.ptsOfBOn L₀) (fun L => G.meetPt L₀ L)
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
      apply length_le_two_of_nodup_three _ (filter_nodup _ (filter_nodup _ hnd))
      intro L₁ h₁ L₂ h₂ L₃ h₃
      have hf₁ := List.mem_filter.mp h₁
      have hf₂ := List.mem_filter.mp h₂
      have hf₃ := List.mem_filter.mp h₃
      have ho₁ := List.mem_filter.mp hf₁.1
      have ho₂ := List.mem_filter.mp hf₂.1
      have ho₃ := List.mem_filter.mp hf₃.1
      have hl₁ := List.mem_filter.mp ho₁.1
      have hl₂ := List.mem_filter.mp ho₂.1
      have hl₃ := List.mem_filter.mp ho₃.1
      have hm₁ : G.meetPt L₀ L₁ = P := by simpa using hf₁.2
      have hm₂ : G.meetPt L₀ L₂ = P := by simpa using hf₂.2
      have hm₃ : G.meetPt L₀ L₃ = P := by simpa using hf₃.2
      have hne₁ : L₁ ≠ L₀ := by simpa using ho₁.2
      have hne₂ : L₂ ≠ L₀ := by simpa using ho₂.2
      have hne₃ : L₃ ≠ L₀ := by simpa using ho₃.2
      have he₁ : G.excess L₁ ≥ 5 := by simpa using hl₁.2
      have he₂ : G.excess L₂ ≥ 5 := by simpa using hl₂.2
      have he₃ : G.excess L₃ ≥ 5 := by simpa using hl₃.2
      have hon₁ : G.onLine P L₁ := by
        rw [← hm₁]
        exact G.meetPt_on_right L₀ hL₀ L₁ hl₁.1 hne₁.symm (by omega) he₁
      have hon₂ : G.onLine P L₂ := by
        rw [← hm₂]
        exact G.meetPt_on_right L₀ hL₀ L₂ hl₂.1 hne₂.symm (by omega) he₂
      have hon₃ : G.onLine P L₃ := by
        rw [← hm₃]
        exact G.meetPt_on_right L₀ hL₀ L₃ hl₃.1 hne₃.symm (by omega) he₃
      exact G.at_most_three_large_at_B P hP_info.1
        L₀ hL₀ L₁ hl₁.1 L₂ hl₂.1 L₃ hl₃.1
        hP_info.2 hon₁ hon₂ hon₃ (by omega) he₁ he₂ he₃ hne₁ hne₂ hne₃
  have hpts_len : (G.ptsOfBOn L₀).length = G.t + 5 := by
    rw [G.ptsOfBOn_length L₀ hL₀, he₀]
    omega
  unfold other at hother; omega

/-- Combined upper bound matching the exact case split in the proof:
    - If a 6-line or 7-line occurs: `Δ ≤ 12*t + 105` (189 for `t=7`, 201 for `t=8`, 177 for `t=6`).
    - Otherwise, if a 5-line occurs: `Δ ≤ 10*t + 55` (125 for `t=7`, 135 for `t=8`, 115 for `t=6`).
    - Otherwise: `Δ ≤ 0`. -/
theorem delta_upper_bound_cases (G : CountingGeometry) :
    (G.c6 + G.c7 ≥ 1 ∧ delta G.es ≤ 12 * (G.t : Int) + 105) ∨
    (G.c6 = 0 ∧ G.c7 = 0 ∧ G.c5 ≥ 1 ∧ delta G.es ≤ 10 * (G.t : Int) + 55) ∨
    (G.c5 = 0 ∧ G.c6 = 0 ∧ G.c7 = 0 ∧ delta G.es ≤ 0) := by
  have hd := G.delta_le_counts_G
  have hc7 := G.c7_le_one
  by_cases h67 : G.c6 + G.c7 ≥ 1
  · left
    refine ⟨h67, ?_⟩
    have hfilt : (G.allLines.filter (fun L => decide (G.excess L ≥ 6))).length ≥ 1 := by
      have hlen : (G.allLines.filter (fun L => decide (G.excess L ≥ 6))).length =
          G.c6 + G.c7 := by
        have hsum : ∀ xs : List G.Line, (∀ L ∈ xs, G.excess L ≤ 7) →
            (xs.filter (fun L => decide (G.excess L ≥ 6))).length =
              countEq 6 (xs.map G.excess) + countEq 7 (xs.map G.excess) := by
          intro xs
          induction xs with
          | nil => intro _; simp [countEq]
          | cons L ls ih =>
            intro hle
            have hL : G.excess L ≤ 7 := hle L (by simp)
            have ih' := ih (fun x hx => hle x (by simp [hx]))
            simp only [List.filter_cons, List.map_cons, countEq]
            by_cases h6 : G.excess L ≥ 6
            · have hcases : G.excess L = 6 ∨ G.excess L = 7 := by omega
              rcases hcases with h | h <;> (simp [h, ge_iff_le] at ih' ⊢; omega)
            · have hne6 : G.excess L ≠ 6 := by omega
              have hne7 : G.excess L ≠ 7 := by omega
              simp [h6, hne6, hne7]
              omega
        exact hsum G.allLines G.excess_le_seven
      omega
    obtain ⟨L₀, hL₀, he₀_b⟩ := exists_mem_of_filter_pos _ G.allLines hfilt
    have he₀ : G.excess L₀ ≥ 6 := by simpa using he₀_b
    have htot := G.large_le_of_6_or_7 L₀ hL₀ he₀
    omega
  · right
    have hc60 : G.c6 = 0 := by omega
    have hc70 : G.c7 = 0 := by omega
    by_cases h5 : G.c5 ≥ 1
    · left
      refine ⟨hc60, hc70, h5, ?_⟩
      have hfilt : (G.allLines.filter (fun L => decide (G.excess L = 5))).length ≥ 1 := by
        rw [← countEq_map_eq_filter_length G.excess 5 G.allLines]
        exact h5
      obtain ⟨L₀, hL₀, he₀_b⟩ := exists_mem_of_filter_pos _ G.allLines hfilt
      have he₀ : G.excess L₀ = 5 := by simpa using he₀_b
      have htot := G.large_le_of_only_5 L₀ hL₀ he₀
      omega
    · right
      have hc50 : G.c5 = 0 := by omega
      exact ⟨hc50, hc60, hc70, by omega⟩

theorem delta_le_12t_add_105 (G : CountingGeometry) :
    delta G.es ≤ 12 * (G.t : Int) + 105 := by
  rcases G.delta_upper_bound_cases with ⟨_, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ <;> omega

theorem delta_eq_357_of_t7 (G : CountingGeometry) (ht : G.t = 7) :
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

/-- Main theorem: the 146-point upper bound counting contradiction (`t = 7`, `N = 126`).
    `Δ = 357`, whereas the local restrictions force `Δ ≤ 189` (or `≤ 125`, or `≤ 0`). -/
theorem contradiction_146 (G : CountingGeometry) (ht : G.t = 7) : False := by
  have hΔ : delta G.es = 357 := G.delta_eq_357_of_t7 ht
  have hUB : delta G.es ≤ 12 * (G.t : Int) + 105 := G.delta_le_12t_add_105
  omega

/-- Companion theorem: the 129-point upper bound counting contradiction (`t = 8`, `N = 143`).
    `Δ = 325`, whereas the local restrictions force `Δ ≤ 201` (or `≤ 135`, or `≤ 0`). -/
theorem contradiction_129 (G : CountingGeometry) (ht : G.t = 8) : False := by
  have hN143 : G.N = 143 := by have := G.hN; omega
  have hLen : G.es.length = 273 := by simp [es, G.allLines_len]
  have hInc : sumInc 8 G.es = 17 * 143 := by
    have h := G.first_incidence
    rw [ht, hN143] at h
    exact h
  have hPairs : sumOrderedPairs 8 G.es = 143 * (143 - 1) := by
    have h := G.second_incidence
    rw [ht, hN143] at h
    exact h
  have hΔ : delta G.es = 325 := delta_eq_325_t8 G.es hLen hInc hPairs
  have hUB : delta G.es ≤ 12 * (G.t : Int) + 105 := G.delta_le_12t_add_105
  omega

/-- Companion theorem: the 109-point sixfold blocking set contradiction (`t = 6`, `N = 109`).
    `Δ = 357`, whereas the local restrictions force `Δ ≤ 177` (or `≤ 115`, or `≤ 0`). -/
theorem contradiction_109 (G : CountingGeometry) (ht : G.t = 6) : False := by
  have hN109 : G.N = 109 := by have := G.hN; omega
  have hLen : G.es.length = 273 := by simp [es, G.allLines_len]
  have hInc : sumInc 6 G.es = 17 * 109 := by
    have h := G.first_incidence
    rw [ht, hN109] at h
    exact h
  have hPairs : sumOrderedPairs 6 G.es = 109 * (109 - 1) := by
    have h := G.second_incidence
    rw [ht, hN109] at h
    exact h
  have hΔ : delta G.es = 357 := delta_eq_357_t6 G.es hLen hInc hPairs
  have hUB : delta G.es ≤ 12 * (G.t : Int) + 105 := G.delta_le_12t_add_105
  omega

end CountingGeometry

end Arc146Counting
#print axioms Arc146Counting.CountingGeometry.contradiction_146
