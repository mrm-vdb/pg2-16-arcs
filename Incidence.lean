import Std

/-!
Incidence counts in a plane of order 16. The finite point set B is a list
without repetitions. The first two incidence identities hold for any such B.
The pencil and intersection consequences use |B| = 17 t + 7, with t arbitrary.
All sums below are the standard List.sum of a mapped list of integers.
-/

namespace Arc146Incidence

structure Plane (Point Line : Type) where
  allLines : List Line
  allLines_nodup : allLines.Nodup
  allLines_len : allLines.length = 273
  complete : ∀ L, L ∈ allLines
  incident : Point → Line → Bool
  pencilSize : ∀ P, (allLines.filter (incident P)).length = 17
  join : ∀ P Q, P ≠ Q → ∃ L, incident P L = true ∧ incident Q L = true ∧
    ∀ K, incident P K = true → incident Q K = true → K = L
  meetPt : Line → Line → Point
  meet_left : ∀ L K, L ≠ K → incident (meetPt L K) L = true
  meet_right : ∀ L K, L ≠ K → incident (meetPt L K) K = true

variable {α β : Type}

def sumBy (xs : List α) (f : α → Int) : Int := (xs.map f).sum

@[simp] theorem sum_nil (f : α → Int) : sumBy [] f = 0 := by simp [sumBy]
@[simp] theorem sum_cons (x : α) (xs : List α) (f : α → Int) :
    sumBy (x :: xs) f = f x + sumBy xs f := by simp [sumBy]

theorem sum_congr (xs : List α) (f g : α → Int) (h : ∀ x ∈ xs, f x = g x) :
    sumBy xs f = sumBy xs g := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [sum_cons, sum_cons, h x (by simp), ih (fun y hy => h y (by simp [hy]))]

theorem sum_const (xs : List α) (c : Int) :
    sumBy xs (fun _ => c) = (xs.length : Int) * c := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [sum_cons, ih, List.length_cons, Int.natCast_add, Int.add_mul]
    simp [Int.add_comm]

theorem sum_add (xs : List α) (f g : α → Int) :
    sumBy xs (fun x => f x + g x) = sumBy xs f + sumBy xs g := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [sum_cons, sum_cons, sum_cons, ih]
    omega

theorem swap (xs : List α) (ys : List β) (f : α → β → Int) :
    sumBy xs (fun x => sumBy ys (f x)) =
    sumBy ys (fun y => sumBy xs (fun x => f x y)) := by
  induction xs with
  | nil => simp [sum_const]
  | cons x xs ih =>
    simp only [sum_cons]
    rw [ih, sum_add]

theorem sum_filter (xs : List α) (p : α → Bool) (f : α → Int) :
    sumBy (xs.filter p) f = sumBy xs (fun x => if p x then f x else 0) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases h : p x <;> simp [h, ih]

theorem filter_len (xs : List α) (p : α → Bool) :
    ((xs.filter p).length : Int) = sumBy xs (fun x => if p x then 1 else 0) := by
  rw [← sum_filter xs p (fun _ => 1), sum_const, Int.mul_one]

theorem sum_hit [DecidableEq α] (xs : List α) (a : α) (c : Int)
    (h : xs.Nodup) :
    sumBy xs (fun x => if x = a then c else 0) = if a ∈ xs then c else 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.nodup_cons.mp h
    rw [sum_cons, ih hxs]
    by_cases hxa : x = a
    · subst x
      simp [hx]
    · simp [hxa, Ne.symm hxa]

namespace Plane
variable {Point Line : Type} (G : Plane Point Line)

def ptsOfBOn (B : List Point) (L : Line) := B.filter (fun P => G.incident P L)
def size (B : List Point) (L : Line) : Int := (G.ptsOfBOn B L).length
def excess (B : List Point) (t : Nat) (L : Line) := G.size B L - (t : Int)
def pencil (P : Point) := G.allLines.filter (G.incident P)

theorem mem_pencil (P : Point) (L : Line) :
    L ∈ G.pencil P ↔ G.incident P L = true := by
  simp [pencil, G.complete]

theorem mem_ptsOfBOn (B : List Point) (L : Line) (P : Point) :
    P ∈ G.ptsOfBOn B L ↔ P ∈ B ∧ G.incident P L = true := List.mem_filter

theorem size_eq (B : List Point) (t : Nat) (L : Line) :
    G.size B L = G.excess B t L + (t : Int) := by simp [excess]

theorem ptsOfBOn_length (B : List Point) (t : Nat) (L : Line) :
    (G.ptsOfBOn B L).length = (G.excess B t L + (t : Int)).toNat := by
  rw [← G.size_eq]
  simp [size]

/-- Count a line sum by first choosing a point in B. -/
theorem incidence_swap (B : List Point) (ls : List Line) (f : Line → Int) :
    sumBy ls (fun L => G.size B L * f L) =
    sumBy B (fun P => sumBy (ls.filter (G.incident P)) f) := by
  have hh : ∀ L, G.size B L * f L =
      sumBy B (fun P => if G.incident P L then f L else 0) := by
    intro L
    rw [← sum_filter B (fun P => G.incident P L) (fun _ => f L), sum_const]
    rfl
  simp only [hh, sum_filter]
  exact swap ls B (fun L P => if G.incident P L then f L else 0)

theorem first_incidence (B : List Point) (t : Nat) :
    sumBy G.allLines (fun L => G.excess B t L + (t : Int)) =
    17 * (B.length : Int) := by
  have h := G.incidence_swap B G.allLines (fun _ => 1)
  simp only [Int.mul_one, sum_const, G.pencilSize] at h
  simp only [← G.size_eq]
  rw [h]
  omega

/-- The diagonal of the point-pair count has 17 choices. Off the diagonal
    the line joining two points is the only choice. -/
theorem common_count [DecidableEq Point] (P Q : Point) :
    (((G.pencil P).filter (G.incident Q)).length : Int) =
    1 + (if Q = P then 16 else 0) := by
  classical
  rw [filter_len]
  by_cases h : Q = P
  · subst Q
    have hh : sumBy (G.pencil P) (fun L => if G.incident P L then 1 else 0) =
        sumBy (G.pencil P) (fun _ => 1) := by
      apply sum_congr
      intro L hL
      simp [(G.mem_pencil P L).mp hL]
    rw [hh, sum_const]
    simp [pencil, G.pencilSize]
  · obtain ⟨L,hP,hQ,hu⟩ := G.join P Q (Ne.symm h)
    have hL : L ∈ G.pencil P := (G.mem_pencil P L).mpr hP
    have hun : (G.pencil P).Nodup := G.allLines_nodup.filter (G.incident P)
    have hh : sumBy (G.pencil P) (fun K => if G.incident Q K then 1 else 0) =
        sumBy (G.pencil P) (fun K => if K = L then 1 else 0) := by
      apply sum_congr
      intro K hK
      by_cases hkl : K = L
      · subst K
        simp [hQ]
      · have hkq : ¬ G.incident Q K = true :=
          fun hk => hkl (hu K ((G.mem_pencil P K).mp hK) hk)
        simp [hkl, hkq]
    rw [hh, sum_hit (G.pencil P) L 1 hun]
    simp [hL, h]

theorem pencil_incidence [DecidableEq Point] (B : List Point) (hB : B.Nodup)
    (P : Point) :
    sumBy (G.pencil P) (G.size B) =
      (B.length : Int) + (if P ∈ B then 16 else 0) := by
  have h := G.incidence_swap B (G.pencil P) (fun _ => 1)
  simp only [Int.mul_one, sum_const, G.common_count] at h
  rw [h, sum_add, sum_const, sum_hit B P 16 hB, Int.mul_one]

theorem pencil_sub (B : List Point) (c : Int) (P : Point) :
    sumBy (G.pencil P) (fun L => G.size B L - c) =
      sumBy (G.pencil P) (G.size B) - 17 * c := by
  simp only [Int.sub_eq_add_neg]
  rw [sum_add, sum_const]
  have hh : (G.pencil P).length = 17 := G.pencilSize P
  rw [hh, Int.mul_neg]; rfl

theorem pencil_sum [DecidableEq Point] (B : List Point) (hB : B.Nodup)
    (t : Nat) (hn : B.length = 17 * t + 7) (P : Point) :
    sumBy (G.pencil P) (G.excess B t) = if P ∈ B then 23 else 7 := by
  unfold excess
  rw [G.pencil_sub, G.pencil_incidence B hB]
  split <;> omega

theorem second_incidence (B : List Point) (hB : B.Nodup) (t : Nat) :
    sumBy G.allLines (fun L =>
      (G.excess B t L + (t : Int)) * (G.excess B t L + (t : Int) - 1)) =
      (B.length : Int) * ((B.length : Int) - 1) := by
  classical
  simp only [← G.size_eq]
  rw [G.incidence_swap B G.allLines (fun L => G.size B L - 1)]
  rw [← sum_const B ((B.length : Int) - 1)]
  apply sum_congr
  intro P hP
  change sumBy (G.pencil P) (fun L => G.size B L - 1) = _
  rw [G.pencil_sub, G.pencil_incidence B hB, ite_eq_left hP]
  omega

theorem sum_nonneg (xs : List α) (f : α → Int) (hf : ∀ a, 0 ≤ f a) :
    0 ≤ sumBy xs f := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [sum_cons]
    have := hf a
    omega

theorem single_le_sum (xs : List α) (f : α → Int) (hf : ∀ a, 0 ≤ f a)
    (x : α) (hx : x ∈ xs) : f x ≤ sumBy xs f := by
  induction xs with
  | nil => simp at hx
  | cons a xs ih =>
    rw [sum_cons]
    rcases List.mem_cons.mp hx with he|ht
    · subst x
      have := sum_nonneg xs f hf
      omega
    · have := hf a
      have hh := ih ht
      omega

theorem pair_le_sum (xs : List α) (f : α → Int) (hf : ∀ a, 0 ≤ f a)
    (x y : α) (hx : x ∈ xs) (hy : y ∈ xs) (hne : x ≠ y) :
    f x + f y ≤ sumBy xs f := by
  induction xs with
  | nil => simp at hx
  | cons a xs ih =>
    rw [sum_cons]
    rcases List.mem_cons.mp hx with hx|hx <;>
      rcases List.mem_cons.mp hy with hy|hy
    · exact False.elim (hne (hx.trans hy.symm))
    · have := single_le_sum xs f hf y hy
      subst x
      omega
    · have := single_le_sum xs f hf x hx
      subst y
      omega
    · have := hf a
      have hh := ih hx hy
      omega

/-- All lines have the blocking lower bound. -/
def Blocks (B : List Point) (t : Nat) : Prop :=
  ∀ L, t ≤ (G.ptsOfBOn B L).length

theorem excess_nonneg {B : List Point} {t : Nat} (hb : G.Blocks B t)
    (L : Line) : 0 ≤ G.excess B t L := by
  have := hb L
  unfold excess size
  omega

theorem excess_le_seven_of_outside {B : List Point} {t : Nat}
    (hB : B.Nodup) (hn : B.length = 17 * t + 7) (hb : G.Blocks B t)
    {P : Point} {L : Line} (hout : P ∉ B) (hL : G.incident P L = true) :
    G.excess B t L ≤ 7 := by
  classical
  have h := single_le_sum (G.pencil P) (G.excess B t) (G.excess_nonneg hb)
    L ((G.mem_pencil P L).mpr hL)
  rw [G.pencil_sum B hB t hn P] at h
  simp [hout] at h
  exact h

theorem meet_of_sum_gt_seven {B : List Point} {t : Nat}
    (hB : B.Nodup) (hn : B.length = 17 * t + 7) (hb : G.Blocks B t)
    {L K : Line} (hne : L ≠ K) (hlarge : G.excess B t L + G.excess B t K > 7) :
    G.meetPt L K ∈ B := by
  classical
  let P := G.meetPt L K
  have hL : L ∈ G.pencil P := (G.mem_pencil P L).mpr (G.meet_left L K hne)
  have hK : K ∈ G.pencil P := (G.mem_pencil P K).mpr (G.meet_right L K hne)
  have h := pair_le_sum (G.pencil P) (G.excess B t)
    (G.excess_nonneg hb) L K hL hK hne
  rw [G.pencil_sum B hB t hn P] at h
  change P ∈ B
  split at h
  · assumption
  · omega

theorem meetPt_inB {B : List Point} {t : Nat}
    (hB : B.Nodup) (hn : B.length = 17 * t + 7) (hb : G.Blocks B t)
    {L K : Line} (hne : L ≠ K) (hL : G.excess B t L ≥ 5)
    (hK : G.excess B t K ≥ 5) : G.meetPt L K ∈ B :=
  G.meet_of_sum_gt_seven hB hn hb hne (by omega)


/-- A line of excess above seven is contained in B. -/
theorem whole_of_large {B : List Point} {t : Nat}
    (hB : B.Nodup) (hn : B.length = 17 * t + 7) (hb : G.Blocks B t)
    {L : Line} (hl : G.excess B t L > 7)
    {P : Point} (hP : G.incident P L = true) : P ∈ B := by
  classical
  by_cases h : P ∈ B
  · exact h
  · have := G.excess_le_seven_of_outside hB hn hb h hP
    omega

/-- At most two entries in a pencil are above seven. -/
theorem at_most_two_large {B : List Point} {t : Nat}
    (hB : B.Nodup) (hn : B.length = 17 * t + 7) (hb : G.Blocks B t)
    (P : Point) :
    ((G.pencil P).filter (fun L => decide (G.excess B t L > 7))).length ≤ 2 := by
  classical
  have aux (ls : List Line) :
      8 * (((ls.filter (fun L => decide (G.excess B t L > 7))).length : Nat) : Int)
        ≤ sumBy ls (G.excess B t) := by
    induction ls with
    | nil => simp
    | cons L ls ih =>
      rw [sum_cons]
      have h := G.excess_nonneg hb L
      by_cases h' : G.excess B t L > 7
      · simp only [List.filter_cons, decide_eq_true h', ↓reduceIte, List.length_cons]
        omega
      · simp only [List.filter_cons, decide_eq_false h', Bool.false_eq_true, ↓reduceIte]
        omega
  have h := aux (G.pencil P)
  rw [G.pencil_sum B hB t hn P] at h
  split at h <;> omega

/-- The order-16 line-size axiom is needed only for this numerical conclusion.
    The preceding identities do not require a separate enumeration of points. -/
theorem excess_of_large {B : List Point} {t : Nat}
    (hB : B.Nodup) (hn : B.length = 17 * t + 7) (hb : G.Blocks B t)
    {L : Line} (hl : G.excess B t L > 7)
    (points : List Point) (hnodup : points.Nodup)
    (hmem : ∀ P, P ∈ points ↔ G.incident P L = true)
    (hsize : points.length = 17) : G.excess B t L = (17 : Int) - t := by
  have h₁ : points ⊆ G.ptsOfBOn B L := by
    intro P hP
    have hi := (hmem P).mp hP
    exact (G.mem_ptsOfBOn B L P).mpr ⟨G.whole_of_large hB hn hb hl hi, hi⟩
  have h₂ : G.ptsOfBOn B L ⊆ points := by
    intro P hP
    exact (hmem P).mpr ((G.mem_ptsOfBOn B L P).mp hP).2
  have hd : (G.ptsOfBOn B L).Nodup := hB.filter _
  have := hnodup.length_le_of_subset h₁
  have := hd.length_le_of_subset h₂
  unfold excess size
  omega

end Plane
end Arc146Incidence
