import Plane

/-!
Projective coordinatization independent of any proposed arc.
Fix P and choose a labeling of its pencil by F ∪ {∞}. For each finite
label t, take its line for the line at infinity. On the other lines the
new affine abscissa is 1/(v+t) for finite v ≠ t, or 0 at the old ∞.
The chart conditions below refer only to points, lines and incidence.
-/
open Arc146Proof Arc146Incidence
namespace PlaneBound

variable {F Point Line : Type} [CharTwoField16 F]
attribute [local instance] CharTwoField16.decEq
local infixl:65 " +F " => CharTwoField16.add
local infixl:70 " *F " => CharTwoField16.mul
local notation "zF" => (CharTwoField16.zero : F)
local notation "oF" => (CharTwoField16.one : F)
local notation "elems" => (CharTwoField16.elems : List F)

structure Chart (G : Plane Point Line) (P : Point) (H : Line)
    (axis : F → Line) where
  xy : Point → F × F
  dir : F → Point
  distinct : ∀ a b, dir a = dir b → a = b
  horizon : ∀ a, G.incident (dir a) H = true
  vertical : ∀ X a, G.incident X (axis a) = true ↔
    (G.incident X H = true ∧ X = P) ∨ (G.incident X H = false ∧ (xy X).1 = a)
  parallel : ∀ u k : F, ∃ L, ∀ X, G.incident X L = true ↔
    (G.incident X H = true ∧ X = dir u) ∨
    (G.incident X H = false ∧ (xy X).1 +F u *F (xy X).2 = k)

structure Frame (F : Type) [CharTwoField16 F] (G : Plane Point Line)
    (P : Point) (I O U : Line) where
  lin : F → Line
  zero : lin CharTwoField16.zero = I
  one : lin CharTwoField16.one = U
  projective : (G.pencil P).Perm (O :: CharTwoField16.elems.map lin)
  charts : ∀ t, Chart G P (lin t) (fun a =>
    if a = CharTwoField16.zero then O else lin (CharTwoField16.add (CharTwoField16.inv a) t))

def Coordinatized (S : FinitePlane Point Line) (F : Type) [CharTwoField16 F] : Prop :=
  ∀ P I O U, S.incident P I = true → S.incident P O = true →
    S.incident P U = true → O ≠ I → U ≠ I → O ≠ U → Nonempty (Frame F S.toPlane P I O U)

theorem divided {α : Type} (xs : List α) (p : α → Bool) :
    (xs.filter p).length + (xs.filter (fun x => !(p x))).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases h : p a <;> simp [h] <;> omega

theorem injNodup {α β : Type} {xs : List α} {f : α → β}
    (h : xs.Nodup) (hh : ∀ a b, f a = f b → a = b) : (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨ha,hx⟩ := List.nodup_cons.mp h
    refine List.nodup_cons.mpr ⟨?_,ih hx⟩
    intro hm
    obtain ⟨v,hv,he⟩ := List.mem_map.mp hm
    exact ha ((hh v a he) ▸ hv)

theorem esum {α : Type} {xs ys : List α} (e : α → Int) (hp : xs.Perm ys) :
    sumBy xs e = sumBy ys e := by
  induction hp with
  | nil => rfl
  | cons _ _ ih => simp only [sum_cons, ih]
  | swap => simp only [sum_cons]; omega
  | trans _ _ ih ij => exact ih.trans ij

def copies (e : F → Nat) (ls : List F) := ls.flatMap (fun x => List.replicate (e x) x)

theorem count_copies (e : F → Nat) (ls : List F) (hn : ls.Nodup) (a : F) :
    (copies e ls).count a = if a ∈ ls then e a else 0 := by
  induction ls with
  | nil => simp [copies]
  | cons v ls ih =>
    obtain ⟨hv,hl⟩ := List.nodup_cons.mp hn
    change (List.replicate (e v) v ++ copies e ls).count a = _
    rw [List.count_append, List.count_replicate, ih hl]
    by_cases h : v = a
    · subst v; simp [hv]
    · simp [h, Ne.symm h]

omit [CharTwoField16 F] in
theorem copies_len {G : Plane Point Line} {B : List Point} (hb : G.Blocks B 7)
    (l : F → Line) (ls : List F) :
    ((copies (fun x => (G.excess B 7 (l x)).toNat) ls).length : Int) =
      sumBy (ls.map l) (G.excess B 7) := by
  induction ls with
  | nil => rfl
  | cons v ls ih =>
    have hv := G.excess_nonneg hb (l v)
    simp only [copies, List.flatMap_cons, List.length_append, List.length_replicate,
      List.map_cons, sum_cons, Int.natCast_add] at *
    omega

theorem shift_count (xs : List F) (t a : F) :
    (xs.map (fun x => x +F t)).count a = xs.count (a +F t) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have key : (x +F t = a) ↔ x = a +F t := by
      constructor
      · intro h
        rw [← h, CharTwoField16.add_assoc, CharTwoField16.add_self, CharTwoField16.add_zero]
      · intro h
        rw [h, CharTwoField16.add_assoc, CharTwoField16.add_self, CharTwoField16.add_zero]
    simp [List.count_cons,ih,key]

