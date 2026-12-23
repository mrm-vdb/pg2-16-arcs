import Std

/-!
# Polynomial lemmas for the proposed 146-point bound
Independent of the geometry and of Count.lean. These results hold in any field
with the listed operations and laws. The full geometric implication is open here.
-/

namespace Arc146Proof

/-! ### 1. Characteristic-2 Finite Field of Order 16 -/

class CharTwoField16 (F : Type) where
  decEq : DecidableEq F
  zero : F
  one : F
  add : F → F → F
  mul : F → F → F
  inv : F → F
  add_comm : ∀ a b, add a b = add b a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_zero : ∀ a, add a zero = a
  add_self : ∀ a, add a a = zero
  mul_comm : ∀ a b, mul a b = mul b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_one : ∀ a, mul a one = a
  mul_zero : ∀ a, mul a zero = zero
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one
  zero_ne_one : zero ≠ one
  elems : List F
  elems_nodup : elems.Nodup
  elems_len : elems.length = 16
  elems_mem : ∀ a : F, a ∈ elems

section FieldLemmas
variable {F : Type} [CharTwoField16 F]

attribute [instance_reducible] CharTwoField16.decEq
attribute [local instance] CharTwoField16.decEq
local infixl:65 " +F " => CharTwoField16.add
local infixl:70 " *F " => CharTwoField16.mul
local notation "zF" => (CharTwoField16.zero : F)
local notation "oF" => (CharTwoField16.one : F)

theorem zero_addF (a : F) : zF +F a = a := by
  rw [CharTwoField16.add_comm, CharTwoField16.add_zero]

theorem one_mulF (a : F) : oF *F a = a := by
  rw [CharTwoField16.mul_comm, CharTwoField16.mul_one]

theorem zero_mulF (a : F) : zF *F a = zF := by
  rw [CharTwoField16.mul_comm, CharTwoField16.mul_zero]

theorem add_left_commF (a b c : F) : a +F (b +F c) = b +F (a +F c) := by
  rw [← CharTwoField16.add_assoc, CharTwoField16.add_comm a b, CharTwoField16.add_assoc]

theorem mul_left_commF (a b c : F) : a *F (b *F c) = b *F (a *F c) := by
  rw [← CharTwoField16.mul_assoc, CharTwoField16.mul_comm a b, CharTwoField16.mul_assoc]

theorem right_distribF (a b c : F) : (a +F b) *F c = a *F c +F b *F c := by
  rw [CharTwoField16.mul_comm, CharTwoField16.left_distrib,
      CharTwoField16.mul_comm c a, CharTwoField16.mul_comm c b]

theorem add_left_cancelF {a b c : F} (h : a +F b = a +F c) : b = c := by
  have h1 := congrArg (fun x => a +F x) h
  rw [← CharTwoField16.add_assoc, ← CharTwoField16.add_assoc,
      CharTwoField16.add_self, zero_addF, zero_addF] at h1
  exact h1

theorem add_eq_zero_iffF {a b : F} : a +F b = zF ↔ a = b := by
  constructor
  · intro h
    apply add_left_cancelF (a := a)
    rw [h, CharTwoField16.add_self]
  · intro h; subst h; exact CharTwoField16.add_self a

theorem mul_eq_zeroF {a b : F} (h : a *F b = zF) : a = zF ∨ b = zF := by
  by_cases ha : a = zF
  · exact Or.inl ha
  · right
    have hi := CharTwoField16.mul_inv_cancel a ha
    have h1 := congrArg (fun x => CharTwoField16.inv a *F x) h
    rw [CharTwoField16.mul_zero, ← CharTwoField16.mul_assoc,
        CharTwoField16.mul_comm (CharTwoField16.inv a) a, hi, one_mulF] at h1
    exact h1

theorem mul_ne_zeroF {a b : F} (ha : a ≠ zF) (hb : b ≠ zF) : a *F b ≠ zF := by
  intro h
  rcases mul_eq_zeroF h with h1 | h2
  · exact ha h1
  · exact hb h2

theorem inv_mul_cancelF {a : F} (ha : a ≠ zF) : CharTwoField16.inv a *F a = oF := by
  rw [CharTwoField16.mul_comm]; exact CharTwoField16.mul_inv_cancel a ha

def fpow (a : F) : Nat → F
  | 0 => oF
  | n + 1 => a *F fpow a n

theorem fpow_zero (a : F) : fpow a 0 = oF := rfl
theorem fpow_succ (a : F) (n : Nat) : fpow a (n + 1) = a *F fpow a n := rfl
theorem fpow_one (a : F) : fpow a 1 = a := by simp [fpow, CharTwoField16.mul_one]

theorem fpow_add (a : F) (m n : Nat) : fpow a (m + n) = fpow a m *F fpow a n := by
  induction m with
  | zero => simp [fpow, one_mulF]
  | succ m ih =>
    rw [Nat.succ_add, fpow_succ, fpow_succ, ih, CharTwoField16.mul_assoc]

theorem fpow_mul_distrib (a b : F) (n : Nat) : fpow (a *F b) n = fpow a n *F fpow b n := by
  induction n with
  | zero => simp [fpow, CharTwoField16.mul_one]
  | succ n ih =>
    simp only [fpow_succ, ih]
    rw [CharTwoField16.mul_assoc, CharTwoField16.mul_assoc,
        ← CharTwoField16.mul_assoc b (fpow a n) (fpow b n),
        CharTwoField16.mul_comm b (fpow a n),
        CharTwoField16.mul_assoc]

theorem fpow_add_two (a b : F) : fpow (a +F b) 2 = fpow a 2 +F fpow b 2 := by
  simp only [fpow, CharTwoField16.mul_one]
  rw [right_distribF, CharTwoField16.left_distrib, CharTwoField16.left_distrib,
      CharTwoField16.mul_comm b a]
  rw [CharTwoField16.add_assoc, ← CharTwoField16.add_assoc (a *F b),
      CharTwoField16.add_self, zero_addF]

theorem fpow_add_pow2 (a b : F) : ∀ k : Nat, fpow (a +F b) (2 ^ k) = fpow a (2 ^ k) +F fpow b (2 ^ k)
  | 0 => by simp [fpow_one]
  | k + 1 => by
    have h1 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by omega
    rw [h1, fpow_add, fpow_add, fpow_add, fpow_add_pow2 a b k]
    have := fpow_add_two (fpow a (2 ^ k)) (fpow b (2 ^ k))
    simpa [fpow, CharTwoField16.mul_one] using this

theorem fpow_add_16 (a b : F) : fpow (a +F b) 16 = fpow a 16 +F fpow b 16 :=
  fpow_add_pow2 a b 4

def fprod : List F → F
  | [] => oF
  | a :: xs => a *F fprod xs

theorem fprod_ne_zero {xs : List F} (h : ∀ x ∈ xs, x ≠ zF) : fprod xs ≠ zF := by
  induction xs with
  | nil => exact fun h0 => CharTwoField16.zero_ne_one h0.symm
  | cons x xs ih =>
    simp only [fprod]
    exact mul_ne_zeroF (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

theorem fprod_map_mul (c : F) (xs : List F) :
    fprod (xs.map (fun x => c *F x)) = fpow c xs.length *F fprod xs := by
  induction xs with
  | nil => simp [fprod, fpow, one_mulF]
  | cons x xs ih =>
    simp only [List.map_cons, fprod, List.length_cons, fpow_succ, ih]
    rw [CharTwoField16.mul_assoc, CharTwoField16.mul_assoc,
        ← CharTwoField16.mul_assoc x (fpow c xs.length),
        CharTwoField16.mul_comm x (fpow c xs.length),
        CharTwoField16.mul_assoc]

theorem fprod_perm {xs ys : List F} (hp : xs.Perm ys) : fprod xs = fprod ys := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp [fprod, ih]
  | swap x y l =>
    simp only [fprod, ← CharTwoField16.mul_assoc, CharTwoField16.mul_comm x y]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem fpow_15_eq_one {c : F} (hc : c ≠ zF) : fpow c 15 = oF := by
  let nz := (CharTwoField16.elems (F := F)).filter (fun x => decide (x ≠ zF))
  have hnd : nz.Nodup := (CharTwoField16.elems_nodup (F := F)).filter _
  have hmem : ∀ x : F, x ∈ nz ↔ x ≠ zF := by
    intro x
    simp [nz, CharTwoField16.elems_mem]
  have hlen : nz.length = 15 := by
    have hsplit : (CharTwoField16.elems (F := F).filter (fun x => decide (x = zF))).length +
        (CharTwoField16.elems (F := F).filter (fun x => !(decide (x = zF)))).length =
        (CharTwoField16.elems (F := F)).length := by
      clear nz hnd hmem
      induction (CharTwoField16.elems (F := F)) with
      | nil => simp
      | cons a as ih =>
        by_cases ha : a = zF <;> simp [ha] <;> omega
    have hz_eq : (CharTwoField16.elems (F := F).filter (fun x => decide (x = zF))).length = 1 := by
      have h0mem : zF ∈ (CharTwoField16.elems (F := F)).filter (fun x => decide (x = zF)) := by
        simp [CharTwoField16.elems_mem]
      have hnd0 : ((CharTwoField16.elems (F := F)).filter (fun x => decide (x = zF))).Nodup :=
        (CharTwoField16.elems_nodup (F := F)).filter _
      cases hfl : (CharTwoField16.elems (F := F)).filter (fun x => decide (x = zF)) with
      | nil => simp [hfl] at h0mem
      | cons a rest =>
        cases rest with
        | nil => rfl
        | cons b rest' =>
          have h0 : a = zF := by
            have hm : a ∈ (CharTwoField16.elems (F := F)).filter (fun x => decide (x = zF)) := by
              rw [hfl]; exact List.mem_cons_self
            simpa using (List.mem_filter.mp hm).2
          have h1 : b = zF := by
            have hm : b ∈ (CharTwoField16.elems (F := F)).filter (fun x => decide (x = zF)) := by
              rw [hfl]; exact List.mem_cons_of_mem a List.mem_cons_self
            simpa using (List.mem_filter.mp hm).2
          rw [hfl] at hnd0
          have hnot : a ∉ b :: rest' := (List.nodup_cons.mp hnd0).1
          exact False.elim (hnot (by rw [h0, ← h1]; exact List.mem_cons_self))
    have hnz_eq : CharTwoField16.elems (F := F).filter (fun x => !(decide (x = zF))) = nz := by
      apply List.filter_congr
      intro x _
      by_cases hx : x = zF <;> simp [hx]
    rw [hnz_eq, hz_eq, CharTwoField16.elems_len] at hsplit
    omega
  let mapped := nz.map (fun x => c *F x)
  have hm_nd : mapped.Nodup := by
    have hinj : ∀ a b : F, c *F a = c *F b → a = b := by
      intro a b hab
      have h1 := congrArg (fun x => CharTwoField16.inv c *F x) hab
      rw [← CharTwoField16.mul_assoc, ← CharTwoField16.mul_assoc,
          inv_mul_cancelF hc, one_mulF, one_mulF] at h1
      exact h1
    have hmap_nd : ∀ xs : List F, xs.Nodup → (xs.map (fun x => c *F x)).Nodup := by
      intro xs
      induction xs with
      | nil => intro _; simp
      | cons a as iha =>
        intro hxs
        have ha' := List.nodup_cons.mp hxs
        simp only [List.map_cons, List.nodup_cons]
        refine ⟨?_, iha ha'.2⟩
        intro hm
        rcases List.mem_map.mp hm with ⟨b, hb, hba⟩
        exact ha'.1 (hinj a b hba.symm ▸ hb)
    exact hmap_nd nz hnd
  have hm_mem : ∀ x, x ∈ mapped ↔ x ∈ nz := by
    intro x
    constructor
    · intro hx
      rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
      exact (hmem _).mpr (mul_ne_zeroF hc ((hmem y).mp hy))
    · intro hx
      apply List.mem_map.mpr
      refine ⟨CharTwoField16.inv c *F x, ?_, ?_⟩
      · exact (hmem _).mpr (mul_ne_zeroF (by
          intro h0; have := CharTwoField16.mul_inv_cancel c hc
          rw [h0, CharTwoField16.mul_zero] at this
          exact CharTwoField16.zero_ne_one this) ((hmem x).mp hx))
      · rw [← CharTwoField16.mul_assoc, CharTwoField16.mul_inv_cancel c hc, one_mulF]
  have hperm : mapped.Perm nz := by
    apply (List.perm_ext_iff_of_nodup hm_nd hnd).mpr
    exact hm_mem
  have hprod_eq : fprod mapped = fprod nz := fprod_perm hperm
  rw [fprod_map_mul, hlen] at hprod_eq
  have hnz_ne : fprod nz ≠ zF := fprod_ne_zero (fun x hx => (hmem x).mp hx)
  have hmul : (fpow c 15 +F oF) *F fprod nz = zF := by
    rw [right_distribF, one_mulF, hprod_eq, CharTwoField16.add_self]
  rcases mul_eq_zeroF hmul with h | h
  · exact add_eq_zero_iffF.mp h
  · exact False.elim (hnz_ne h)

theorem fpow_16_eq_self (c : F) : fpow c 16 = c := by
  by_cases hc : c = zF
  · subst hc
    simp [fpow, zero_mulF]
  · have h16 : 16 = 1 + 15 := rfl
    rw [h16, fpow_add, fpow_one, fpow_15_eq_one hc, CharTwoField16.mul_one]

/-! ### 2. Univariate Polynomials over `F` -/

abbrev Poly (F : Type) := List F

def coeff (p : Poly F) (i : Nat) : F :=
  match p, i with
  | [], _ => zF
  | a :: _, 0 => a
  | _ :: p, i + 1 => coeff p i

theorem coeff_singleton_zero (i : Nat) : coeff [zF] i = zF := by
  cases i <;> rfl

def EqP (p q : Poly F) : Prop := ∀ i, coeff p i = coeff q i

theorem EqP_refl (p : Poly F) : EqP p p := fun _ => rfl
theorem EqP_symm {p q : Poly F} (h : EqP p q) : EqP q p := fun i => (h i).symm
theorem EqP_trans {p q r : Poly F} (h1 : EqP p q) (h2 : EqP q r) : EqP p r :=
  fun i => (h1 i).trans (h2 i)

def DegLE (p : Poly F) (d : Nat) : Prop := ∀ i, d < i → coeff p i = zF

theorem DegLE_mono {p : Poly F} {d1 d2 : Nat} (h : DegLE p d1) (hle : d1 ≤ d2) :
    DegLE p d2 := fun i hi => h i (Nat.lt_of_le_of_lt hle hi)

theorem DegLE_nil (d : Nat) : DegLE ([] : Poly F) d := by
  intro i _; simp [coeff]

theorem DegLE_cons {a : F} {p : Poly F} {d : Nat} (h : DegLE p d) :
    DegLE (a :: p) (d + 1) := by
  intro i hi
  cases i with
  | zero => omega
  | succ i => exact h i (by omega)

theorem DegLE_of_EqP {p q : Poly F} {d : Nat} (heq : EqP p q) (h : DegLE p d) :
    DegLE q d := fun i hi => (heq i).symm.trans (h i hi)

def pX : Poly F := [zF, oF]
def pOne : Poly F := [oF]

def padd : Poly F → Poly F → Poly F
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a +F b) :: padd p q

theorem coeff_padd (p q : Poly F) (i : Nat) : coeff (padd p q) i = coeff p i +F coeff q i := by
  induction p generalizing q i with
  | nil => simp [padd, coeff, zero_addF]
  | cons a p ih =>
    cases q with
    | nil => simp [padd, coeff, CharTwoField16.add_zero]
    | cons b q =>
      cases i with
      | zero => simp [padd, coeff]
      | succ i => exact ih q i

theorem DegLE_padd {p q : Poly F} {d : Nat} (hp : DegLE p d) (hq : DegLE q d) :
    DegLE (padd p q) d := by
  intro i hi
  rw [coeff_padd, hp i hi, hq i hi, CharTwoField16.add_zero]

theorem padd_self_eq_nil (p : Poly F) : EqP (padd p p) [] := by
  intro i; rw [coeff_padd, CharTwoField16.add_self]; rfl

def pscale (c : F) : Poly F → Poly F
  | [] => []
  | a :: p => (c *F a) :: pscale c p

theorem coeff_pscale (c : F) (p : Poly F) (i : Nat) :
    coeff (pscale c p) i = c *F coeff p i := by
  induction p generalizing i with
  | nil => simp [pscale, coeff, CharTwoField16.mul_zero]
  | cons a p ih =>
    cases i with
    | zero => simp [pscale, coeff]
    | succ i => exact ih i

theorem DegLE_pscale (c : F) {p : Poly F} {d : Nat} (hp : DegLE p d) :
    DegLE (pscale c p) d := by
  intro i hi
  rw [coeff_pscale, hp i hi, CharTwoField16.mul_zero]

def pmul : Poly F → Poly F → Poly F
  | [], _ => []
  | a :: p, q => padd (pscale a q) (zF :: pmul p q)

theorem pmul_nil_right (p : Poly F) : EqP (pmul p []) [] := by
  induction p with
  | nil => exact EqP_refl _
  | cons a p ih =>
    intro i
    rw [pmul, coeff_padd, coeff_pscale]
    cases i with
    | zero => simp [coeff, CharTwoField16.mul_zero, CharTwoField16.add_zero]
    | succ i =>
      simp only [coeff, CharTwoField16.mul_zero, zero_addF]
      exact ih i

theorem coeff_pmul_congr {p1 p2 q1 q2 : Poly F} (hp : EqP p1 p2) (hq : EqP q1 q2) :
    EqP (pmul p1 q1) (pmul p2 q2) := by
  have hzero_left : ∀ r : Poly F, EqP r [] → ∀ i, coeff (pmul r q2) i = zF := by
    intro r hr
    induction r with
    | nil => intro i; rfl
    | cons c r' ihr =>
      intro i
      rw [pmul, coeff_padd, coeff_pscale, show c = zF from hr 0, zero_mulF, zero_addF]
      cases i with
      | zero => rfl
      | succ i => exact ihr (fun k => hr (k + 1)) i
  have hzero_left1 : ∀ r : Poly F, EqP r [] → ∀ i, coeff (pmul r q1) i = zF := by
    intro r hr
    induction r with
    | nil => intro i; rfl
    | cons c r' ihr =>
      intro i
      rw [pmul, coeff_padd, coeff_pscale, show c = zF from hr 0, zero_mulF, zero_addF]
      cases i with
      | zero => rfl
      | succ i => exact ihr (fun k => hr (k + 1)) i
  induction p1 generalizing p2 with
  | nil => intro i; exact (hzero_left p2 (EqP_symm hp) i).symm
  | cons a p1' ih =>
    cases p2 with
    | nil => intro i; exact hzero_left1 (a :: p1') hp i
    | cons b p2' =>
      have hab : a = b := hp 0
      have hp' : EqP p1' p2' := fun j => hp (j + 1)
      intro i
      rw [pmul, pmul, coeff_padd, coeff_padd, coeff_pscale, coeff_pscale, hab, hq i]
      cases i with
      | zero => rfl
      | succ i =>
        simp only [coeff]
        exact congrArg (fun x => b *F coeff q2 (i + 1) +F x) (ih hp' i)

theorem coeff_pmul_zero (p q : Poly F) : coeff (pmul p q) 0 = coeff p 0 *F coeff q 0 := by
  cases p with
  | nil => simp [pmul, coeff, zero_mulF]
  | cons a p => simp [pmul, coeff_padd, coeff_pscale, coeff, CharTwoField16.add_zero]

theorem pmul_add_right (p q r : Poly F) :
    EqP (pmul p (padd q r)) (padd (pmul p q) (pmul p r)) := by
  induction p with
  | nil => intro i; simp [pmul, coeff_padd, coeff, CharTwoField16.add_zero]
  | cons a p ih =>
    intro i
    simp only [pmul, coeff_padd, coeff_pscale]
    rw [CharTwoField16.left_distrib]
    cases i with
    | zero =>
      simp only [coeff, CharTwoField16.add_zero]
    | succ i =>
      simp only [coeff, ih i]
      rw [coeff_padd, CharTwoField16.add_assoc, CharTwoField16.add_assoc,
          add_left_commF (a *F coeff r (i + 1))]

theorem pmul_add_left (p q r : Poly F) :
    EqP (pmul (padd p q) r) (padd (pmul p r) (pmul q r)) := by
  induction p generalizing q with
  | nil => intro i; simp [padd, pmul]
  | cons a p ih =>
    cases q with
    | nil => intro i; simp [padd, pmul, coeff_padd, coeff, CharTwoField16.add_zero]
    | cons b q =>
      intro i
      simp only [padd, pmul, coeff_padd, coeff_pscale, right_distribF]
      cases i with
      | zero => simp only [coeff, CharTwoField16.add_zero]
      | succ i =>
        simp only [coeff, ih q i]
        rw [coeff_padd, CharTwoField16.add_assoc, CharTwoField16.add_assoc,
            add_left_commF (b *F coeff r (i + 1))]

theorem DegLE_pmul {p q : Poly F} {d1 d2 : Nat} (hp : DegLE p d1) (hq : DegLE q d2) :
    DegLE (pmul p q) (d1 + d2) := by
  induction p generalizing d1 with
  | nil => exact DegLE_nil _
  | cons a p ih =>
    cases d1 with
    | zero =>
      have hp0 : DegLE p 0 → ∀ i, coeff p i = zF := fun _ => fun j => hp (j + 1) (by omega)
      intro i hi
      rw [pmul, coeff_padd, coeff_pscale, hq i (by omega), CharTwoField16.mul_zero, zero_addF]
      cases i with
      | zero => rfl
      | succ i =>
        simp only [coeff]
        have hz : ∀ r : Poly F, (∀ j, coeff r j = zF) → ∀ k, coeff (pmul r q) k = zF := by
          intro r hr
          induction r with
          | nil => intro k; rfl
          | cons c r' ihr =>
            intro k
            rw [pmul, coeff_padd, coeff_pscale, show c = zF from hr 0, zero_mulF, zero_addF]
            cases k with
            | zero => rfl
            | succ k => exact ihr (fun j => hr (j + 1)) k
        exact hz p (fun j => hp (j + 1) (by omega)) i
    | succ d1 =>
      have hp' : DegLE p d1 := fun i hi => hp (i + 1) (by omega)
      have h1 : DegLE (pscale a q) (d1 + 1 + d2) :=
        DegLE_mono (DegLE_pscale a hq) (by omega)
      have h2 : DegLE (zF :: pmul p q) (d1 + 1 + d2) := by
        have := DegLE_cons (a := zF) (ih hp')
        exact DegLE_mono this (by omega)
      exact DegLE_padd h1 h2

theorem pmul_one_left (p : Poly F) : EqP (pmul pOne p) p := by
  intro i
  simp [pOne, pmul, coeff_padd, coeff_pscale, one_mulF]
  cases i <;> simp [coeff, CharTwoField16.add_zero]

theorem pmul_X_left (p : Poly F) (i : Nat) : coeff (pmul pX p) (i + 1) = coeff p i := by
  simp [pX, pmul, coeff_padd, coeff_pscale, zero_mulF, zero_addF, one_mulF, coeff,
        coeff_singleton_zero, CharTwoField16.add_zero]

theorem pmul_X_zero (p : Poly F) : coeff (pmul pX p) 0 = zF := by
  simp [pX, pmul, coeff_padd, coeff_pscale, zero_mulF, zero_addF, coeff]

def linFac (a : F) : Poly F := [a, oF]

theorem coeff_pmul_linFac_zero (a : F) (p : Poly F) :
    coeff (pmul (linFac a) p) 0 = a *F coeff p 0 := by
  simp [linFac, pmul, coeff_padd, coeff_pscale, coeff, CharTwoField16.add_zero]

theorem coeff_pmul_linFac_succ (a : F) (p : Poly F) (i : Nat) :
    coeff (pmul (linFac a) p) (i + 1) = a *F coeff p (i + 1) +F coeff p i := by
  simp [linFac, pmul, coeff_padd, coeff_pscale, one_mulF, coeff,
        coeff_singleton_zero, CharTwoField16.add_zero]

theorem DegLE_linFac (a : F) : DegLE (linFac a) 1 := by
  intro i hi
  cases i with
  | zero => omega
  | succ i =>
    cases i with
    | zero => omega
    | succ i => rfl

def ppow (p : Poly F) : Nat → Poly F
  | 0 => pOne
  | n + 1 => pmul p (ppow p n)

def peval (p : Poly F) (x : F) : F :=
  match p with
  | [] => zF
  | a :: p => a +F x *F peval p x

theorem peval_congr {p q : Poly F} (h : EqP p q) (x : F) : peval p x = peval q x := by
  have hzero : ∀ r : Poly F, EqP r [] → peval r x = zF := by
    intro r hr
    induction r with
    | nil => rfl
    | cons c r' ihr =>
      simp only [peval, show c = zF from hr 0, zero_addF, ihr (fun j => hr (j + 1)),
                 CharTwoField16.mul_zero]
  induction p generalizing q with
  | nil => exact (hzero q (EqP_symm h)).symm
  | cons a p ih =>
    cases q with
    | nil => exact hzero (a :: p) h
    | cons b q =>
      simp only [peval, show a = b from h 0, ih (fun i => h (i + 1))]

theorem peval_padd (p q : Poly F) (x : F) : peval (padd p q) x = peval p x +F peval q x := by
  induction p generalizing q with
  | nil => simp [padd, peval, zero_addF]
  | cons a p ih =>
    cases q with
    | nil => simp [padd, peval, CharTwoField16.add_zero]
    | cons b q =>
      simp only [padd, peval, ih q, CharTwoField16.left_distrib]
      rw [CharTwoField16.add_assoc, CharTwoField16.add_assoc,
          ← CharTwoField16.add_assoc (x *F peval p x),
          CharTwoField16.add_comm (x *F peval p x) b,
          CharTwoField16.add_assoc]

theorem peval_pscale (c : F) (p : Poly F) (x : F) : peval (pscale c p) x = c *F peval p x := by
  induction p with
  | nil => simp [pscale, peval, CharTwoField16.mul_zero]
  | cons a p ih =>
    simp only [pscale, peval, ih, CharTwoField16.left_distrib, mul_left_commF]

theorem peval_pmul (p q : Poly F) (x : F) : peval (pmul p q) x = peval p x *F peval q x := by
  induction p with
  | nil => simp [pmul, peval, zero_mulF]
  | cons a p ih =>
    simp only [pmul, peval_padd, peval_pscale, peval, zero_addF, ih,
               right_distribF, CharTwoField16.mul_assoc]

theorem peval_linFac (a x : F) : peval (linFac a) x = x +F a := by
  simp [linFac, peval, CharTwoField16.mul_zero, CharTwoField16.add_zero,
        CharTwoField16.mul_one, CharTwoField16.add_comm]

theorem peval_ppow (p : Poly F) (n : Nat) (x : F) : peval (ppow p n) x = fpow (peval p x) n := by
  induction n with
  | zero => simp [ppow, pOne, peval, fpow, CharTwoField16.mul_zero, CharTwoField16.add_zero]
  | succ n ih => simp [ppow, peval_pmul, fpow, ih]

theorem peval_pX (x : F) : peval pX x = x := by
  simp [pX, peval, zero_addF, CharTwoField16.mul_one, CharTwoField16.mul_zero, CharTwoField16.add_zero]

/-! ### 3. Factor Theorem and Root Bound -/

def quotLin (r : F) : Poly F → Poly F
  | [] => []
  | _ :: p =>
    let q := quotLin r p
    peval p r :: q

theorem factor_theorem (r : F) (p : Poly F) :
    EqP p (padd [peval p r] (pmul (linFac r) (quotLin r p))) := by
  induction p with
  | nil =>
    intro i
    rw [peval, quotLin, coeff_padd, pmul_nil_right (linFac r) i, coeff_singleton_zero,
        zero_addF]
  | cons a p ih =>
    intro i
    cases i with
    | zero =>
      simp only [coeff, peval, quotLin, coeff_padd, coeff_pmul_linFac_zero]
      rw [CharTwoField16.add_assoc, CharTwoField16.add_self, CharTwoField16.add_zero]
    | succ i =>
      have hrec := ih i
      simp only [coeff, quotLin, coeff_padd, coeff_pmul_linFac_succ]
      change coeff p i = coeff [peval (a :: p) r] (i + 1) +F
        (r *F coeff (quotLin r p) i +F coeff (peval p r :: quotLin r p) i)
      have hz0 : ∀ x : F, coeff [x] (i + 1) = zF := fun _ => rfl
      rw [hz0, zero_addF]
      cases i with
      | zero =>
        simp only [coeff, coeff_padd, coeff_pmul_linFac_zero] at hrec ⊢
        rw [CharTwoField16.add_comm]; exact hrec
      | succ i =>
        simp only [coeff, coeff_padd, coeff_pmul_linFac_succ] at hrec ⊢
        rw [zero_addF] at hrec
        exact hrec

theorem DegLE_quotLin (r : F) {p : Poly F} {d : Nat} (h : DegLE p (d + 1)) :
    DegLE (quotLin r p) d := by
  have hz : ∀ r' : Poly F, (∀ j, coeff r' j = zF) → ∀ k, coeff (quotLin r r') k = zF := by
    intro r' hr'
    induction r' with
    | nil => intro k; rfl
    | cons _ s ihs =>
      intro k
      cases k with
      | zero =>
        simp only [quotLin, coeff]
        have hs : EqP s [] := fun j => hr' (j + 1)
        exact peval_congr hs r
      | succ k =>
        exact ihs (fun j => hr' (j + 1)) k
  induction p generalizing d with
  | nil => exact DegLE_nil _
  | cons _ p ih =>
    cases d with
    | zero =>
      intro i hi
      cases i with
      | zero => omega
      | succ i =>
        cases p with
        | nil => rfl
        | cons b p' =>
          cases i with
          | zero =>
            simp only [quotLin, coeff]
            have hs : EqP p' [] := fun j => h (j + 2) (by omega)
            exact peval_congr hs r
          | succ i =>
            exact hz p' (fun j => h (j + 2) (by omega)) i
    | succ d =>
      intro i hi
      cases i with
      | zero => omega
      | succ i =>
        have hp' : DegLE p (d + 1) := fun j hj => h (j + 1) (by omega)
        exact ih hp' i (by omega)

theorem deg_root_bound {d : Nat} {p : Poly F} {rs : List F}
    (hdeg : DegLE p d) (hnd : rs.Nodup) (hlen : rs.length > d)
    (hroots : ∀ r ∈ rs, peval p r = zF) :
    EqP p [] := by
  induction d generalizing p rs with
  | zero =>
    cases rs with
    | nil => simp at hlen
    | cons r _ =>
      have hr : peval p r = zF := hroots r (by simp)
      have hc0 : coeff p 0 = zF := by
        cases p with
        | nil => rfl
        | cons a p' =>
          have hp' : ∀ j, coeff p' j = zF := fun j => hdeg (j + 1) (by omega)
          have hev : peval p' r = zF := by
            clear hr hdeg hnd hlen hroots a
            induction p' with
            | nil => rfl
            | cons c t iht =>
              simp only [peval, show c = zF from hp' 0, zero_addF,
                         iht (fun j => hp' (j + 1)), CharTwoField16.mul_zero]
          simp only [peval, hev, CharTwoField16.mul_zero, CharTwoField16.add_zero] at hr
          exact hr
      intro i
      cases i with
      | zero => exact hc0
      | succ i => exact hdeg (i + 1) (by omega)
  | succ d ih =>
    cases rs with
    | nil => simp at hlen
    | cons r rs' =>
      have hnd' := List.nodup_cons.mp hnd
      have hr : peval p r = zF := hroots r (by simp)
      have hfac := factor_theorem r p
      have hfac' : EqP p (pmul (linFac r) (quotLin r p)) := by
        intro i
        have := hfac i
        rw [coeff_padd, hr] at this
        have hz : coeff [zF] i = zF := by cases i <;> rfl
        rw [hz, zero_addF] at this
        exact this
      have hq_deg : DegLE (quotLin r p) d := DegLE_quotLin r hdeg
      have hq_roots : ∀ s ∈ rs', peval (quotLin r p) s = zF := by
        intro s hs
        have hps : peval p s = zF := hroots s (by simp [hs])
        rw [peval_congr hfac' s, peval_pmul, peval_linFac] at hps
        rcases mul_eq_zeroF hps with hsr | hqs
        · have : s = r := add_eq_zero_iffF.mp hsr
          exact False.elim (hnd'.1 (this ▸ hs))
        · exact hqs
      have hq_zero : EqP (quotLin r p) [] :=
        ih hq_deg hnd'.2 (by simp at hlen; omega) hq_roots
      intro i
      rw [hfac' i]
      exact (coeff_pmul_congr (EqP_refl (linFac r)) hq_zero i).trans (pmul_nil_right (linFac r) i)

/-! ### 4. Homogeneous Binary Polynomials and Root Bound -/

def evalHomog (h : Poly F) (d : Nat) (U V : F) : F :=
  match d with
  | 0 => coeff h 0
  | d + 1 => coeff h 0 *F fpow U (d + 1) +F V *F evalHomog (h.drop 1) d U V

theorem evalHomog_add (h1 h2 : Poly F) (d : Nat) (U V : F) :
    evalHomog (padd h1 h2) d U V = evalHomog h1 d U V +F evalHomog h2 d U V := by
  induction d generalizing h1 h2 with
  | zero => exact coeff_padd h1 h2 0
  | succ d ih =>
    simp only [evalHomog, coeff_padd, right_distribF]
    have hdrop : (padd h1 h2).drop 1 = padd (h1.drop 1) (h2.drop 1) := by
      cases h1 with
      | nil => cases h2 <;> rfl
      | cons a p =>
        cases h2 with
        | nil => cases p <;> rfl
        | cons b q => rfl
    rw [hdrop, ih, CharTwoField16.left_distrib]
    rw [CharTwoField16.add_assoc, CharTwoField16.add_assoc,
        ← CharTwoField16.add_assoc (coeff h2 0 *F fpow U (d + 1)),
        CharTwoField16.add_comm (coeff h2 0 *F fpow U (d + 1)),
        CharTwoField16.add_assoc]

theorem evalHomog_congr {h1 h2 : Poly F} (heq : EqP h1 h2) (d : Nat) (U V : F) :
    evalHomog h1 d U V = evalHomog h2 d U V := by
  induction d generalizing h1 h2 with
  | zero => exact heq 0
  | succ d ih =>
    simp only [evalHomog, heq 0]
    have hd : EqP (h1.drop 1) (h2.drop 1) := by
      intro i
      cases h1 <;> cases h2 <;> simp only [List.drop] <;> exact heq (i + 1)
    rw [ih hd]

theorem evalHomog_pscale (c : F) (h : Poly F) (d : Nat) (U V : F) :
    evalHomog (pscale c h) d U V = c *F evalHomog h d U V := by
  induction d generalizing h with
  | zero => exact coeff_pscale c h 0
  | succ d ih =>
    simp only [evalHomog, coeff_pscale, CharTwoField16.left_distrib]
    have hd : (pscale c h).drop 1 = pscale c (h.drop 1) := by cases h <;> rfl
    rw [hd, ih, CharTwoField16.mul_assoc, mul_left_commF V c]

theorem evalHomog_succ_of_degLE (h : Poly F) (d : Nat) (hdeg : DegLE h d) (U V : F) :
    evalHomog h (d + 1) U V = U *F evalHomog h d U V := by
  induction d generalizing h with
  | zero =>
    change coeff h 0 *F fpow U 1 +F V *F coeff (h.drop 1) 0 = U *F coeff h 0
    have h1 : coeff (h.drop 1) 0 = zF := by
      cases h with
      | nil => rfl
      | cons _ _ => exact hdeg 1 (by omega)
    rw [fpow_one, h1, CharTwoField16.mul_zero, CharTwoField16.add_zero,
        CharTwoField16.mul_comm]
  | succ d ih =>
    have hdeg' : DegLE (h.drop 1) d := by
      intro i hi
      cases h with
      | nil => rfl
      | cons _ _ => exact hdeg (i + 1) (by omega)
    change coeff h 0 *F fpow U (d + 2) +F V *F evalHomog (h.drop 1) (d + 1) U V =
      U *F (coeff h 0 *F fpow U (d + 1) +F V *F evalHomog (h.drop 1) d U V)
    rw [ih (h.drop 1) hdeg', fpow_succ U (d + 1), CharTwoField16.left_distrib,
        mul_left_commF (coeff h 0) U, mul_left_commF V U]

theorem drop1_pmul_lin (x y : F) (h : Poly F) :
    EqP ((pmul [x, y] h).drop 1) (padd (pscale x (h.drop 1)) (pscale y h)) := by
  intro i
  have hl : coeff ((pmul [x, y] h).drop 1) i = coeff (pmul [x, y] h) (i + 1) := by
    cases hpm : pmul [x, y] h <;> simp [coeff]
  rw [hl, coeff_padd, coeff_pscale, coeff_pscale]
  have hd : coeff (h.drop 1) i = coeff h (i + 1) := by
    cases h <;> simp [coeff]
  rw [hd]
  simp [pmul, coeff_padd, coeff_pscale, coeff, coeff_singleton_zero, CharTwoField16.add_zero]

theorem evalHomog_mul_lin (x y : F) (h : Poly F) (d : Nat) (hdeg : DegLE h d) (U V : F) :
    evalHomog (pmul [x, y] h) (d + 1) U V = (U *F x +F V *F y) *F evalHomog h d U V := by
  rw [evalHomog, coeff_pmul_zero, evalHomog_congr (drop1_pmul_lin x y h),
      evalHomog_add, evalHomog_pscale, evalHomog_pscale,
      CharTwoField16.left_distrib]
  have hre : coeff [x, y] 0 = x := rfl
  rw [hre]
  have hassoc1 : x *F coeff h 0 *F fpow U (d + 1) +F
      (V *F (x *F evalHomog (h.drop 1) d U V) +F V *F (y *F evalHomog h d U V)) =
      x *F evalHomog h (d + 1) U V +F (V *F y) *F evalHomog h d U V := by
    rw [← CharTwoField16.add_assoc, evalHomog, CharTwoField16.left_distrib,
        CharTwoField16.mul_assoc, mul_left_commF V x,
        CharTwoField16.mul_assoc V y]
  rw [hassoc1, evalHomog_succ_of_degLE h d hdeg U V,
      ← CharTwoField16.mul_assoc x U, CharTwoField16.mul_comm x U,
      ← right_distribF]

/-! ### 4b. Homogeneous Elementary Symmetric Polynomials (Section 2 of `proof.md`) -/

def prodLin : List F → Poly F
  | [] => pOne
  | a :: as => pmul (linFac a) (prodLin as)

theorem DegLE_prodLin (as : List F) : DegLE (prodLin as) as.length := by
  induction as with
  | nil => intro i hi; cases i with | zero => omega | succ _ => rfl
  | cons a as ih =>
    simp only [prodLin, List.length_cons]
    have := DegLE_pmul (DegLE_linFac a) ih
    exact DegLE_mono this (by omega)

theorem peval_prodLin (as : List F) (x : F) :
    peval (prodLin as) x = fprod (as.map (fun a => x +F a)) := by
  induction as with
  | nil => simp [prodLin, pOne, peval, fprod, CharTwoField16.mul_zero, CharTwoField16.add_zero]
  | cons a as ih =>
    simp [prodLin, peval_pmul, peval_linFac, fprod, ih]

def elemHom : List (F × F) → Nat → Poly F
  | _, 0 => pOne
  | [], _ + 1 => []
  | (x, y) :: rest, m + 1 =>
    padd (elemHom rest (m + 1)) (pmul [x, y] (elemHom rest m))

theorem DegLE_elemHom (pts : List (F × F)) (m : Nat) : DegLE (elemHom pts m) m := by
  induction pts generalizing m with
  | nil =>
    cases m with
    | zero => intro i hi; cases i with | zero => omega | succ _ => rfl
    | succ m => exact DegLE_nil _
  | cons p rest ih =>
    cases m with
    | zero => intro i hi; cases i with | zero => omega | succ _ => rfl
    | succ m =>
      simp only [elemHom]
      apply DegLE_padd (ih (m + 1))
      have hxy : DegLE [p.1, p.2] 1 := by
        intro i hi
        cases i with
        | zero => omega
        | succ i => cases i with | zero => omega | succ _ => rfl
      have := DegLE_pmul hxy (ih m)
      exact DegLE_mono this (by omega)

theorem elemHom_eval (pts : List (F × F)) (m : Nat) (U V : F) (hm : m ≤ pts.length) :
    evalHomog (elemHom pts m) m U V =
      coeff (prodLin (pts.map (fun p => U *F p.1 +F V *F p.2))) (pts.length - m) := by
  induction pts generalizing m with
  | nil =>
    have hm0 : m = 0 := by simpa using hm
    subst hm0
    simp [elemHom, evalHomog, prodLin, pOne, coeff]
  | cons p rest ih =>
    cases m with
    | zero =>
      simp only [elemHom, evalHomog, List.length_cons, Nat.sub_zero, pOne, coeff]
      have hlead : ∀ as : List F, coeff (prodLin as) as.length = oF := by
        intro as
        induction as with
        | nil => rfl
        | cons a as iha =>
          simp only [prodLin, List.length_cons, coeff_pmul_linFac_succ,
                     DegLE_prodLin as (as.length + 1) (by omega),
                     CharTwoField16.mul_zero, zero_addF, iha]
      have := hlead (List.map (fun p => U *F p.1 +F V *F p.2) (p :: rest))
      simpa [prodLin, List.map_cons, List.length_cons] using this.symm
    | succ m =>
      simp only [elemHom, evalHomog_add,
                 evalHomog_mul_lin p.1 p.2 (elemHom rest m) m (DegLE_elemHom rest m) U V,
                 List.map_cons, prodLin, List.length_cons, Nat.succ_sub_succ_eq_sub]
      by_cases hmr : m < rest.length
      · have hsub : rest.length - m = (rest.length - (m + 1)) + 1 := by omega
        rw [hsub, coeff_pmul_linFac_succ, ih (m + 1) (by omega), ih m (by omega), hsub,
            CharTwoField16.add_comm]
      · have hmeq : m = rest.length := by simp at hm; omega
        subst hmeq
        simp only [Nat.sub_self, coeff_pmul_linFac_zero, ih rest.length (Nat.le_refl _)]
        have aux : ∀ (xs : List (F × F)) (k : Nat), xs.length < k →
            evalHomog (elemHom xs k) k U V = zF := by
          intro xs
          induction xs with
          | nil =>
            intro k hk
            cases k with
            | zero => omega
            | succ k =>
              change evalHomog ([] : Poly F) (k+1) U V = zF
              suffices h0 : ∀ n, evalHomog ([] : Poly F) n U V = zF from h0 _
              intro n
              induction n with
              | zero => rfl
              | succ n ih0 => simp [evalHomog, coeff, zero_mulF, CharTwoField16.mul_zero, ih0, zero_addF]
          | cons q qs ihq =>
            intro k hk
            simp only [List.length_cons] at hk
            cases k with
            | zero => omega
            | succ k =>
              simp only [elemHom, evalHomog_add,
                evalHomog_mul_lin q.1 q.2 (elemHom qs k) k (DegLE_elemHom qs k) U V,
                ihq (k+1) (by omega), ihq k (by omega),
                CharTwoField16.mul_zero, zero_addF]
        have he0 := aux rest (rest.length+1) (by omega)
        rw [he0, zero_addF]

/-! ### 5. The `(T^16 + T)^k` Gap Lemma -/

def pT16pT : Poly F := padd (ppow pX 16) pX

theorem coeff_pmul_pX (p : Poly F) (i : Nat) :
    coeff (pmul pX p) i = if i = 0 then zF else coeff p (i - 1) := by
  cases i with
  | zero => exact pmul_X_zero p
  | succ i => exact pmul_X_left p i

theorem coeff_ppow_pX (k : Nat) (p : Poly F) (i : Nat) :
    coeff (pmul (ppow pX k) p) i = if i < k then zF else coeff p (i - k) := by
  induction k generalizing i with
  | zero => simp [ppow, pmul_one_left p i]
  | succ k ih =>
    have hshift : ∀ r : Poly F, EqP (pmul pX r) (zF :: r) := by
      intro r j
      cases j with
      | zero => exact pmul_X_zero r
      | succ j => exact pmul_X_left r j
    have hpm : EqP (pmul (pmul pX (ppow pX k)) p) (zF :: pmul (ppow pX k) p) := by
      intro j
      rw [coeff_pmul_congr (hshift (ppow pX k)) (EqP_refl p) j]
      simp [pmul, coeff_padd, coeff_pscale, zero_mulF, zero_addF]
    rw [ppow, hpm i]
    cases i with
    | zero => simp [coeff]
    | succ i =>
      simp only [coeff, ih i]
      by_cases h : i < k <;> simp [h, Nat.succ_lt_succ_iff]

theorem gap_of_pow_T16pT (k : Nat) :
    (∀ i, 16 * k - 15 < i → i < 16 * k → coeff (ppow (pT16pT (F := F)) k) i = zF) ∧
    DegLE (ppow (pT16pT (F := F)) k) (16 * k) ∧
    coeff (ppow (pT16pT (F := F)) k) (16 * k) = oF := by
  induction k with
  | zero =>
    refine ⟨by intro i h1 h2; omega, ?_, rfl⟩
    intro i hi; cases i with | zero => omega | succ _ => rfl
  | succ k ih =>
    rcases ih with ⟨hgap, hdeg, hlead⟩
    have hmul : ∀ i, coeff (ppow (pT16pT (F := F)) (k + 1)) i =
        coeff (pmul (ppow pX 16) (ppow (pT16pT (F := F)) k)) i +F
        coeff (pmul pX (ppow (pT16pT (F := F)) k)) i := by
      intro i
      rw [ppow, pT16pT, pmul_add_left, coeff_padd]
    refine ⟨?_, ?_, ?_⟩
    · intro i h1 h2
      rw [hmul i, coeff_ppow_pX, coeff_pmul_pX]
      have ht1 : (if i < 16 then zF else coeff (ppow (pT16pT (F := F)) k) (i - 16)) = zF := by
        split
        · rfl
        · exact hgap (i - 16) (by omega) (by omega)
      have ht2 : (if i = 0 then zF else coeff (ppow (pT16pT (F := F)) k) (i - 1)) = zF := by
        split
        · rfl
        · exact hdeg (i - 1) (by omega)
      rw [ht1, ht2, CharTwoField16.add_zero]
    · intro i hi
      rw [hmul i, coeff_ppow_pX, coeff_pmul_pX]
      have ht1 : (if i < 16 then zF else coeff (ppow (pT16pT (F := F)) k) (i - 16)) = zF := by
        split
        · rfl
        · exact hdeg (i - 16) (by omega)
      have ht2 : (if i = 0 then zF else coeff (ppow (pT16pT (F := F)) k) (i - 1)) = zF := by
        split
        · rfl
        · exact hdeg (i - 1) (by omega)
      rw [ht1, ht2, CharTwoField16.add_zero]
    · rw [hmul (16 * (k + 1)), coeff_ppow_pX, coeff_pmul_pX]
      have h1 : ¬(16 * (k + 1) < 16) := by omega
      have h2 : 16 * (k + 1) - 16 = 16 * k := by omega
      have h3 : 16 * (k + 1) ≠ 0 := by omega
      simp only [h1, h3, ↓reduceIte, h2, hlead,
                 hdeg (16 * (k + 1) - 1) (by omega), CharTwoField16.add_zero]

/-! ### 6. Section 3 of `proof.md`: Five Coefficients Suffice -/

/-- A degree-23 homogeneous polynomial `F(X,Y) = ∑_{i=0}^{23} c_i X^{23-i} Y^i`
    satisfying the gap condition `c_i = 0` for `8 ≤ i ≤ 15`. -/
structure GapPoly23 (F : Type) [CharTwoField16 F] where
  c : Nat → F
  gap : ∀ i, 8 ≤ i → i ≤ 15 → c i = CharTwoField16.zero

/-- In characteristic 2, the coefficient of `z^8` in `(1 + z)^i` for `0 ≤ i ≤ 23`
    is `1` iff `8 ≤ i ≤ 15`, and `0` otherwise. -/
theorem coeff_z8_one_add_pow (i : Nat) (hi : i ≤ 23) :
    coeff (ppow [oF, oF] i) 8 = if 8 ≤ i ∧ i ≤ 15 then oF else zF := by
  have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
      i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨
      i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [ppow, pmul, padd, pscale, pOne, coeff,
          CharTwoField16.add_zero, zero_addF, CharTwoField16.add_self,
          CharTwoField16.mul_one, CharTwoField16.mul_zero]

/-- Section 3 (part 1): No whole line is possible. If `c_i = 0` for `i < 10`
    and `c_10 ≠ 0`, this contradicts the gap `c_10 = 0`. -/
theorem no_whole_line_from_gap (G : GapPoly23 F) (hlead : G.c 10 ≠ zF) : False :=
  hlead (G.gap 10 (by omega) (by omega))

/-- Section 3 (part 2): Five coefficients suffice.
    Suppose `f(x) = a*x^17 + b*x^16 + c*x^7 + d*x^6 + g*x^5` is divisible by `(x+1)^5`,
    i.e. `f(1+z) = (1+z)^5 * ...` has zero coefficients at `z^0, z^1, z^2, z^3, z^4`.
    Then `a = b = c = d = g = 0`. -/
theorem five_coeffs_vanish (a b c d g : F)
    (h0 : a +F b +F c +F d +F g = zF)
    (h1 : a +F c +F g = zF)
    (h2 : c +F d = zF)
    (h3 : c = zF)
    (h4 : c +F d +F g = zF) :
    a = zF ∧ b = zF ∧ c = zF ∧ d = zF ∧ g = zF := by
  have hd : d = zF := by
    rw [h3, zero_addF] at h2; exact h2
  have hg : g = zF := by
    rw [h3, hd, zero_addF, zero_addF] at h4; exact h4
  have ha : a = zF := by
    rw [h3, hg, CharTwoField16.add_zero, CharTwoField16.add_zero] at h1; exact h1
  have hb : b = zF := by
    rw [ha, h3, hd, hg, zero_addF, CharTwoField16.add_zero, CharTwoField16.add_zero,
        CharTwoField16.add_zero] at h0
    exact h0
  exact ⟨ha, hb, h3, hd, hg⟩

/-- Exact coefficient identities for `f(1 + z)` where
    `f(x) = a*x^17 + b*x^16 + c*x^7 + d*x^6 + g*x^5` in characteristic 2. -/
theorem shift_five_coeffs_eq (a b c d g : F) :
    let gpoly : Poly F :=
      padd (pscale a (ppow [oF, oF] 17))
        (padd (pscale b (ppow [oF, oF] 16))
          (padd (pscale c (ppow [oF, oF] 7))
            (padd (pscale d (ppow [oF, oF] 6))
              (pscale g (ppow [oF, oF] 5)))))
    coeff gpoly 0 = a +F b +F c +F d +F g ∧
    coeff gpoly 1 = a +F c +F g ∧
    coeff gpoly 2 = c +F d ∧
    coeff gpoly 3 = c ∧
    coeff gpoly 4 = c +F d +F g := by
  dsimp only
  simp only [ppow, pmul, padd, pscale, pOne, coeff,
        CharTwoField16.add_zero, zero_addF, CharTwoField16.add_self,
        CharTwoField16.mul_one, CharTwoField16.mul_zero]
  refine ⟨?_, ?_, trivial, trivial, ?_⟩
  · repeat (first
      | rfl
      | rw [CharTwoField16.add_assoc]
      | rw [CharTwoField16.add_comm _ a]
      | rw [CharTwoField16.add_comm _ b]
      | rw [CharTwoField16.add_comm _ c]
      | rw [CharTwoField16.add_comm _ d]
      | rw [CharTwoField16.add_comm _ g])
  · repeat (first
      | rfl
      | rw [CharTwoField16.add_assoc]
      | rw [CharTwoField16.add_comm _ a]
      | rw [CharTwoField16.add_comm _ c]
      | rw [CharTwoField16.add_comm _ g])
  · repeat (first
      | rfl
      | rw [CharTwoField16.add_assoc]
      | rw [CharTwoField16.add_comm _ c]
      | rw [CharTwoField16.add_comm _ d]
      | rw [CharTwoField16.add_comm _ g])

/-!
## 7. Transfer from the parallel-class factorizations to the vertical coefficient

In an affine chart with vertical direction P, the finite normal (1,t)
acts by x + t y. At most one of the good normals lies outside this chart.
The two factorizations below are the remaining incidence inputs.
-/

theorem fone_pow (n : Nat) : fpow (oF) n = oF := by
  induction n with
  | zero => rfl
  | succ n ih => simp [fpow, ih, CharTwoField16.mul_one]

theorem homog_affine {p : Poly F} {d : Nat} (h : DegLE p d) (t : F) :
    evalHomog p d oF t = peval p t := by
  induction d generalizing p with
  | zero =>
    cases p with
    | nil => rfl
    | cons a p =>
      have hz : EqP p [] := fun i => h (i + 1) (by omega)
      change a = a +F t *F peval p t
      rw [peval_congr hz t]
      simp [peval, CharTwoField16.mul_zero, CharTwoField16.add_zero]
  | succ d ih =>
    have hh : DegLE (p.drop 1) d := by
      intro i hi
      cases p with
      | nil => rfl
      | cons a p => exact h (i+1) (by omega)
    rw [evalHomog, fone_pow, CharTwoField16.mul_one, ih hh]
    cases p with
    | nil => simp [coeff, peval, CharTwoField16.mul_zero, zero_addF]
    | cons a p => rfl

theorem pmul_none (q p : Poly F) (n : Nat)
    (h : ∀ i, i ≤ n → coeff q i = zF ∨ coeff p (n-i) = zF) :
    coeff (pmul q p) n = zF := by
  induction n generalizing q with
  | zero =>
    rw [coeff_pmul_zero]
    rcases h 0 (by omega) with hz | hz
    · rw [hz, zero_mulF]
    · rw [hz, CharTwoField16.mul_zero]
  | succ n ih =>
    cases q with
    | nil => rfl
    | cons a q =>
      have ha : a *F coeff p (n+1) = zF := by
        rcases h 0 (by omega) with hz | hz
        · change a = zF at hz
          rw [hz, zero_mulF]
        · rw [Nat.sub_zero] at hz; rw [hz, CharTwoField16.mul_zero]
      have ht : coeff (pmul q p) n = zF := by
        apply ih
        intro i hi
        simpa only [coeff, Nat.add_sub_add_right] using h (i+1) (by omega)
      simp only [pmul, coeff_padd, coeff_pscale, coeff, ha, ht, zero_addF]

theorem pmul_one_term (q p : Poly F) (n k : Nat) (hk : k ≤ n)
    (hp : coeff p (n-k) = oF)
    (h : ∀ i, i ≤ n → i ≠ k → coeff q i = zF ∨ coeff p (n-i) = zF) :
    coeff (pmul q p) n = coeff q k := by
  induction n generalizing k q with
  | zero =>
    have he : k = 0 := by omega
    subst k
    rw [coeff_pmul_zero, hp, CharTwoField16.mul_one]
  | succ n ih =>
    cases q with
    | nil => rfl
    | cons a q =>
      simp only [pmul, coeff_padd, coeff_pscale, coeff]
      cases k with
      | zero =>
        have ht : coeff (pmul q p) n = zF := by
          apply pmul_none
          intro i hi
          simpa only [coeff, Nat.add_sub_add_right] using h (i+1) (by omega) (by omega)
        rw [Nat.sub_zero] at hp; rw [hp, CharTwoField16.mul_one, ht, CharTwoField16.add_zero]
        rfl
      | succ k =>
        have ha : a *F coeff p (n+1) = zF := by
          rcases h 0 (by omega) (by omega) with hz | hz
          · change a = zF at hz
            rw [hz, zero_mulF]
          · rw [Nat.sub_zero] at hz; rw [hz, CharTwoField16.mul_zero]
        rw [ha, zero_addF]
        rw [Nat.add_sub_add_right] at hp; apply ih q k (by omega) hp
        intro i hi hne
        simpa only [coeff, Nat.add_sub_add_right] using h (i+1) (by omega) (by omega)

def projected (pts : List (F × F)) (t : F) : Poly F :=
  prodLin (pts.map (fun p => oF *F p.1 +F t *F p.2))

theorem vertical_missing (pts : List (F × F)) (e : Nat)
    (he : e ≤ 7) (hc : pts.length + e = 119)
    (rs : List F) (hnd : rs.Nodup) (hr : 9 ≤ rs.length + e)
    (good : ∀ t ∈ rs, ∃ q : Poly F, DegLE q (7-e) ∧
        EqP (projected pts t) (pmul q (ppow pT16pT 7)))
    (v : Poly F) (hv : DegLE v (23-e))
    (vert : EqP (projected pts zF) (pmul v (ppow pT16pT 6))) :
    coeff v 15 = zF := by
  have ide : ∀ t : F, peval (elemHom pts (8-e)) t = coeff (projected pts t) 111 := by
    intro t
    rw [← homog_affine (DegLE_elemHom pts (8-e)),
        elemHom_eval pts (8-e) oF t (by omega)]
    have hi : pts.length - (8-e) = 111 := by omega
    rw [hi]
    rfl
  have hz : EqP (elemHom pts (8-e)) [] := by
    apply deg_root_bound (DegLE_elemHom pts (8-e)) hnd (by omega)
    intro t ht
    obtain ⟨q,hq,eq⟩ := good t ht
    rw [ide, eq 111]
    apply pmul_none
    intro i hi
    by_cases h : 7-e < i
    · exact Or.inl (hq i h)
    · exact Or.inr ((gap_of_pow_T16pT 7).1 (111-i) (by omega) (by omega))
  have hz0 := ide zF
  rw [peval_congr hz zF, vert 111] at hz0
  have hone : coeff (pmul v (ppow pT16pT 6)) 111 = coeff v 15 := by
    refine pmul_one_term v (ppow pT16pT 6) 111 15 (by omega) ?_ ?_
    · rw [show 111-15 = 16*6 by decide]; exact (gap_of_pow_T16pT 6).2.2
    intro i hi hne
    by_cases h : 23-e < i
    · exact Or.inl (hv i h)
    · right
      by_cases hl : i < 15
      · exact (gap_of_pow_T16pT 6).2.1 (111-i) (by omega)
      · exact (gap_of_pow_T16pT 6).1 (111-i) (by omega) (by omega)
  rw [hone] at hz0
  exact hz0.symm
/-!
## 8. Translating one missing coefficient to the entire middle interval
-/

theorem linpow_degree (t : F) (n : Nat) : DegLE (ppow (linFac t) n) n := by
  induction n with
  | zero =>
    intro i hi
    cases i with
    | zero => omega
    | succ i => rfl
  | succ n ih =>
    rw [ppow, Nat.add_comm n 1]
    exact DegLE_pmul (DegLE_linFac t) ih

theorem linpow_scale (t : F) (n j : Nat) :
    coeff (ppow (linFac t) n) j =
      fpow t (n-j) *F coeff (ppow (linFac (oF)) n) j := by
  induction n generalizing j with
  | zero => simp [fpow, one_mulF, ppow]
  | succ n ih =>
    cases j with
    | zero =>
      rw [ppow, ppow, coeff_pmul_linFac_zero, coeff_pmul_linFac_zero, one_mulF,
          ih 0, Nat.sub_zero, Nat.sub_zero, fpow_succ, CharTwoField16.mul_assoc]
    | succ j =>
      rw [ppow, ppow, coeff_pmul_linFac_succ, coeff_pmul_linFac_succ,
          one_mulF, Nat.add_sub_add_right, CharTwoField16.left_distrib, ih j]
      by_cases hj : n < j + 1
      · rw [linpow_degree t n (j+1) hj, linpow_degree (oF) n (j+1) hj,
            CharTwoField16.mul_zero, CharTwoField16.mul_zero]
      · rw [ih (j+1), ← CharTwoField16.mul_assoc,
            ← fpow_succ, show n-(j+1)+1 = n-j by omega]

theorem eighth_power_coeff (t : F) (i : Nat) (hi : i ≤ 23) :
    coeff (ppow (linFac t) i) 8 =
      if 8 ≤ i ∧ i ≤ 15 then fpow t (i-8) else zF := by
  rw [linpow_scale]
  have hx : coeff (ppow (linFac (oF)) i) 8 =
      if 8 ≤ i ∧ i ≤ 15 then oF else zF := coeff_z8_one_add_pow i hi
  rw [hx]
  split
  · exact CharTwoField16.mul_one _
  · exact CharTwoField16.mul_zero _

/-- Sum of c_i (t+Z)^i for i < n. -/
def shifted (c : Nat → F) (t : F) : Nat → Poly F
  | 0 => []
  | n+1 => padd (shifted c t n) (pscale (c n) (ppow (linFac t) n))

theorem step_eight (c : Nat → F) (t : F) (i : Nat) (hi : i ≤ 23) :
    coeff (shifted c t (i+1)) 8 = coeff (shifted c t i) 8 +F
        c i *F (if 8 ≤ i ∧ i ≤ 15 then fpow t (i-8) else zF) := by
  rw [shifted, coeff_padd, coeff_pscale, eighth_power_coeff t i hi]

def middle (c : Nat → F) : Poly F :=
  [c 8, c 9, c 10, c 11, c 12, c 13, c 14, c 15]

theorem shift_eight (c : Nat → F) (t : F) :
    coeff (shifted c t 24) 8 = peval (middle c) t := by
  rw [step_eight c t 23 (by decide)]
  rw [step_eight c t 22 (by decide)]
  rw [step_eight c t 21 (by decide)]
  rw [step_eight c t 20 (by decide)]
  rw [step_eight c t 19 (by decide)]
  rw [step_eight c t 18 (by decide)]
  rw [step_eight c t 17 (by decide)]
  rw [step_eight c t 16 (by decide)]
  rw [step_eight c t 15 (by decide)]
  rw [step_eight c t 14 (by decide)]
  rw [step_eight c t 13 (by decide)]
  rw [step_eight c t 12 (by decide)]
  rw [step_eight c t 11 (by decide)]
  rw [step_eight c t 10 (by decide)]
  rw [step_eight c t 9 (by decide)]
  rw [step_eight c t 8 (by decide)]
  rw [step_eight c t 7 (by decide)]
  rw [step_eight c t 6 (by decide)]
  rw [step_eight c t 5 (by decide)]
  rw [step_eight c t 4 (by decide)]
  rw [step_eight c t 3 (by decide)]
  rw [step_eight c t 2 (by decide)]
  rw [step_eight c t 1 (by decide)]
  rw [step_eight c t 0 (by decide)]
  simp [shifted, coeff, middle, peval, fpow, CharTwoField16.mul_zero,
      CharTwoField16.mul_one, CharTwoField16.add_zero, zero_addF,
      CharTwoField16.left_distrib, CharTwoField16.add_assoc]
  <;> simp only [CharTwoField16.mul_comm,
      mul_left_commF]

theorem list_deg {p : Poly F} {n : Nat} (h : p.length ≤ n+1) : DegLE p n := by
  have aux : ∀ (q : Poly F) (i : Nat), q.length ≤ i → coeff q i = zF := by
    intro q
    induction q with
    | nil => intro i _; rfl
    | cons a q ih =>
      intro i hi
      simp only [List.length_cons] at hi
      cases i with
      | zero => omega
      | succ i => exact ih i (by omega)
  exact fun i hi => aux p i (by omega)

theorem middle_gap (c : Nat → F) (ts : List F)
    (hnd : ts.Nodup) (hn : 8 ≤ ts.length)
    (hzero : ∀ t ∈ ts, coeff (shifted c t 24) 8 = zF) :
    ∀ i, 8 ≤ i → i ≤ 15 → c i = zF := by
  have hz : EqP (middle c) [] := by
    apply deg_root_bound (list_deg (p := middle c) (n := 7) (by simp [middle])) hnd (by omega)
    intro t ht
    rw [← shift_eight]
    exact hzero t ht
  intro i hi hu
  have h : i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hz 0
  · exact hz 1
  · exact hz 2
  · exact hz 3
  · exact hz 4
  · exact hz 5
  · exact hz 6
  · exact hz 7
/-- Exactly the chart data to be obtained from the geometry.
    The vertical line polynomial in each chart is normalized so the index
    eight coefficient agrees with the shifted pencil up to nonzero scale. -/
structure ChartData (c : Nat → F) (t : F) where
  pts : List (F × F)
  e : Nat
  he : e ≤ 7
  hc : pts.length + e = 119
  rs : List F
  hnd : rs.Nodup
  hr : 9 ≤ rs.length + e
  good : ∀ u ∈ rs, ∃ q : Poly F, DegLE q (7-e) ∧
        EqP (projected pts u) (pmul q (ppow pT16pT 7))
  v : Poly F
  hv : DegLE v (23-e)
  vert : EqP (projected pts zF) (pmul v (ppow pT16pT 6))
  scale : F
  scale_ne : scale ≠ zF
  change_of_chart : scale *F coeff (shifted c t 24) 8 = coeff v 15

theorem pencil_gap (c : Nat → F) (ts : List F)
    (hnd : ts.Nodup) (hn : 8 ≤ ts.length)
    (charts : ∀ t ∈ ts, Nonempty (ChartData c t)) :
    ∀ i, 8 ≤ i → i ≤ 15 → c i = zF := by
  apply middle_gap c ts hnd hn
  intro t ht
  obtain ⟨A⟩ := charts t ht
  have hz := vertical_missing A.pts A.e A.he A.hc A.rs A.hnd A.hr A.good A.v A.hv A.vert
  have h := A.change_of_chart.trans hz
  exact (mul_eq_zeroF h).resolve_left A.scale_ne
/-- A coefficient vector with the chart inputs in at least eight distinct directions. -/
def HasCharts (c : Nat → F) : Prop :=
  ∃ ts : List F, ts.Nodup ∧ 8 ≤ ts.length ∧ ∀ t ∈ ts, Nonempty (ChartData c t)

theorem charts_gap {c : Nat → F} (h : HasCharts c) :
    ∀ i, 8 ≤ i → i ≤ 15 → c i = zF := by
  obtain ⟨ts, hn, hl, hs⟩ := h
  exact pencil_gap c ts hn hl hs

/-- Coordinate data after sending three directions to infinity, zero and one.
The coefficient c_i is that of X^(23-i) Y^i. -/
def TripleData (c : Nat → F) : Prop :=
  HasCharts c ∧
  (∃ i, i ≤ 23 ∧ c i ≠ zF) ∧
  (∀ i, i < 6 → c i = zF) ∧
  (∀ i, 19 ≤ i → i ≤ 23 → c i = zF) ∧
  (∀ j, j < 5 → coeff (shifted (fun k => c (23-k)) oF 24) j = zF)

theorem impossible_triple (c : Nat → F) (h : TripleData c) : False := by
  obtain ⟨hch, ⟨i,hi,hne⟩, hinf, horig, hone⟩ := h
  have hg := charts_gap hch
  have form : ∀ j, coeff (shifted (fun k => c (23-k)) oF 24) j =
      coeff (padd (pscale (c 6) (ppow [oF, oF] 17))
        (padd (pscale (c 7) (ppow [oF, oF] 16))
          (padd (pscale (c 16) (ppow [oF, oF] 7))
            (padd (pscale (c 17) (ppow [oF, oF] 6))
              (pscale (c 18) (ppow [oF, oF] 5)))))) j := by
    intro j
    simp only [shifted, coeff_padd, coeff_pscale, coeff, linFac]
    simp only [show 23-0 = 23 by decide,
      show 23-1 = 22 by decide,
      show 23-2 = 21 by decide,
      show 23-3 = 20 by decide,
      show 23-4 = 19 by decide,
      show 23-5 = 18 by decide,
      show 23-6 = 17 by decide,
      show 23-7 = 16 by decide,
      show 23-8 = 15 by decide,
      show 23-9 = 14 by decide,
      show 23-10 = 13 by decide,
      show 23-11 = 12 by decide,
      show 23-12 = 11 by decide,
      show 23-13 = 10 by decide,
      show 23-14 = 9 by decide,
      show 23-15 = 8 by decide,
      show 23-16 = 7 by decide,
      show 23-17 = 6 by decide,
      show 23-18 = 5 by decide,
      show 23-19 = 4 by decide,
      show 23-20 = 3 by decide,
      show 23-21 = 2 by decide,
      show 23-22 = 1 by decide,
      show 23-23 = 0 by decide]
    simp only [hinf 0 (by decide),
      hinf 1 (by decide),
      hinf 2 (by decide),
      hinf 3 (by decide),
      hinf 4 (by decide),
      hinf 5 (by decide),
      hg 8 (by decide) (by decide),
      hg 9 (by decide) (by decide),
      hg 10 (by decide) (by decide),
      hg 11 (by decide) (by decide),
      hg 12 (by decide) (by decide),
      hg 13 (by decide) (by decide),
      hg 14 (by decide) (by decide),
      hg 15 (by decide) (by decide),
      horig 19 (by decide) (by decide),
      horig 20 (by decide) (by decide),
      horig 21 (by decide) (by decide),
      horig 22 (by decide) (by decide),
      horig 23 (by decide) (by decide),
      zero_mulF, CharTwoField16.add_zero, zero_addF]
    simp only [CharTwoField16.add_comm]
  obtain ⟨h0,h1,h2,h3,h4⟩ := shift_five_coeffs_eq (c 6) (c 7) (c 16) (c 17) (c 18)
  rw [← form 0, hone 0 (by decide)] at h0
  rw [← form 1, hone 1 (by decide)] at h1
  rw [← form 2, hone 2 (by decide)] at h2
  rw [← form 3, hone 3 (by decide)] at h3
  rw [← form 4, hone 4 (by decide)] at h4
  obtain ⟨ha,hb,hc,hd,he⟩ := five_coeffs_vanish _ _ _ _ _ h0.symm h1.symm h2.symm h3.symm h4.symm
  apply hne
  have cases : i < 6 ∨ i = 6 ∨ i = 7 ∨ (8 ≤ i ∧ i ≤ 15) ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ 19 ≤ i := by omega
  rcases cases with h | rfl | rfl | h | rfl | rfl | rfl | h
  · exact hinf i h
  · exact ha
  · exact hb
  · exact hg i h.1 h.2
  · exact hc
  · exact hd
  · exact he
  · exact horig i h hi
end FieldLemmas

end Arc146Proof
#print axioms Arc146Proof.deg_root_bound
#print axioms Arc146Proof.elemHom_eval
#print axioms Arc146Proof.gap_of_pow_T16pT
#print axioms Arc146Proof.coeff_z8_one_add_pow
#print axioms Arc146Proof.five_coeffs_vanish
#print axioms Arc146Proof.shift_five_coeffs_eq
#print axioms Arc146Proof.vertical_missing
#print axioms Arc146Proof.middle_gap
#print axioms Arc146Proof.pencil_gap
#print axioms Arc146Proof.impossible_triple
