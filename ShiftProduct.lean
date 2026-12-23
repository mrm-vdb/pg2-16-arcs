import Plane

/-!
Translation of a product of monic linear factors and multiplicity at zero.
All identities use polynomial coefficients rather than pointwise evaluation.
-/

namespace Arc146Proof
variable {F : Type} [CharTwoField16 F]
attribute [local instance] CharTwoField16.decEq
local infixl:65 " +F " => CharTwoField16.add
local infixl:70 " *F " => CharTwoField16.mul
local notation "zF" => (CharTwoField16.zero : F)
local notation "oF" => (CharTwoField16.one : F)

private theorem add_swap_middle (a b c d : F) :
    (a +F b) +F (c +F d) = (a +F c) +F (b +F d) := by
  rw [CharTwoField16.add_assoc, add_left_commF b c d, CharTwoField16.add_assoc a c]

private theorem lin_scaled_coeff (a t : F) (p : Poly F) (i : Nat) :
    coeff (pmul (linFac t) (pscale a p)) i = a *F coeff (pmul (linFac t) p) i := by
  cases i with
  | zero =>
    rw [coeff_pmul_linFac_zero, coeff_pscale, coeff_pmul_linFac_zero, mul_left_commF]
  | succ i =>
    rw [coeff_pmul_linFac_succ, coeff_pscale, coeff_pscale, coeff_pmul_linFac_succ,
        CharTwoField16.left_distrib, mul_left_commF]

private theorem lin_shifted_succ (c : Nat → F) (t : F) (n i : Nat) :
    coeff (pmul (linFac t) (shifted c t (n+1))) i =
      coeff (pmul (linFac t) (shifted c t n)) i +F
        c n *F coeff (ppow (linFac t) (n+1)) i := by
  rw [shifted, pmul_add_right _ _ _ i, coeff_padd, lin_scaled_coeff, ppow]

private theorem shifted_step_coeff (c : Nat → F) (t : F) (n i : Nat) :
    coeff (shifted c t (n+1)) i = coeff (shifted c t n) i +F
        c n *F coeff (ppow (linFac t) n) i := by
  rw [shifted, coeff_padd, coeff_pscale]

/-- At truncation n+1 the constant part of the linear factor sees
    n+1 coefficients, but its degree-one part sees just n. -/
private theorem lin_shifted (a t : F) (p : Poly F) (n i : Nat) :
    coeff (shifted (fun k => coeff (pmul (linFac a) p) k) t (n+1)) i =
      a *F coeff (shifted (fun k => coeff p k) t (n+1)) i +F
      coeff (pmul (linFac t) (shifted (fun k => coeff p k) t n)) i := by
  induction n with
  | zero =>
    simp only [shifted, coeff_padd, coeff_pscale, coeff_pmul_linFac_zero,
               pmul_nil_right _ i, show coeff ([] : Poly F) i = zF by rfl, zero_addF,
               CharTwoField16.add_zero, CharTwoField16.mul_assoc]
  | succ n ih =>
    rw [shifted_step_coeff _ t (n+1), coeff_pmul_linFac_succ, ih,
        shifted_step_coeff (fun k => coeff p k) t (n+1),
        lin_shifted_succ, right_distribF, CharTwoField16.left_distrib,
        CharTwoField16.mul_assoc, add_swap_middle]

private theorem lin_sum_coeff (a t : F) (p : Poly F) (i : Nat) :
    a *F coeff p i +F coeff (pmul (linFac t) p) i =
    coeff (pmul (linFac (a +F t)) p) i := by
  cases i with
  | zero => rw [coeff_pmul_linFac_zero, coeff_pmul_linFac_zero, right_distribF]
  | succ i =>
    rw [coeff_pmul_linFac_succ, coeff_pmul_linFac_succ, right_distribF,
        CharTwoField16.add_assoc]

private theorem shifted_one (t : F) (n i : Nat) :
    coeff (shifted (fun k => coeff pOne k) t (n+1)) i = coeff pOne i := by
  induction n with
  | zero =>
    rw [shifted, coeff_padd, coeff_pscale]
    change zF +F (oF *F coeff pOne i) = _
    rw [zero_addF, one_mulF]
  | succ n ih =>
    rw [shifted, coeff_padd, coeff_pscale, ih]
    have hz : coeff (pOne : Poly F) (n+1) = zF := by rfl
    rw [hz, zero_mulF, CharTwoField16.add_zero]

theorem shifted_prodLin_of_lt (xs : List F) (t : F) (n : Nat) (h : xs.length < n) :
    EqP (shifted (fun k => coeff (prodLin xs) k) t n)
        (prodLin (xs.map (fun x => x +F t))) := by
  induction xs generalizing n with
  | nil =>
    cases n with
    | zero => omega
    | succ n => exact shifted_one t n
  | cons a xs ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [List.length_cons] at h
      have hl : xs.length < n := by omega
      intro i
      rw [prodLin, List.map_cons, prodLin, lin_shifted, shifted_step_coeff _ t n, DegLE_prodLin xs n hl, zero_mulF,
          CharTwoField16.add_zero, lin_sum_coeff]
      exact coeff_pmul_congr (EqP_refl _) (ih n hl) i

theorem shifted_prodLin (xs : List F) (t : F) (h : xs.length ≤ 23) (i : Nat) :
    coeff (shifted (fun k => coeff (prodLin xs) k) t 24) i =
    coeff (prodLin (xs.map (fun x => x +F t))) i :=
  shifted_prodLin_of_lt xs t 24 (by omega) i

theorem prodLin_below_count_zero (ys : List F) (i : Nat) (hi : i < ys.count zF) :
    coeff (prodLin ys) i = zF := by
  induction ys generalizing i with
  | nil => simp at hi
  | cons a ys ih =>
    by_cases h : a = zF
    · subst a
      simp only [List.count_cons, beq_self_eq_true, ite_true] at hi
      cases i with
      | zero => rw [prodLin, coeff_pmul_linFac_zero, zero_mulF]
      | succ i =>
        rw [prodLin, coeff_pmul_linFac_succ, zero_mulF, zero_addF]
        exact ih i (by omega)
    · simp [h] at hi
      cases i with
      | zero => rw [prodLin, coeff_pmul_linFac_zero, ih 0 hi, CharTwoField16.mul_zero]
      | succ i =>
        rw [prodLin, coeff_pmul_linFac_succ, ih (i+1) hi, CharTwoField16.mul_zero,
            zero_addF, ih i (by omega)]

theorem prodLin_at_count_zero (ys : List F) :
    coeff (prodLin ys) (ys.count zF) ≠ zF := by
  induction ys with
  | nil => exact Ne.symm CharTwoField16.zero_ne_one
  | cons a ys ih =>
    by_cases h : a = zF
    · subst a
      simp only [List.count_cons, beq_self_eq_true, ite_true]
      rw [prodLin,
          coeff_pmul_linFac_succ, zero_mulF, zero_addF]
      exact ih
    · have he : (a :: ys).count zF = ys.count zF := by simp [h]
      rw [he, prodLin]
      have hc : coeff (pmul (linFac a) (prodLin ys)) (ys.count zF) =
          a *F coeff (prodLin ys) (ys.count zF) := by
        generalize heq : ys.count zF = k
        cases k with
        | zero => exact coeff_pmul_linFac_zero _ _
        | succ k =>
          rw [coeff_pmul_linFac_succ, prodLin_below_count_zero ys k (by omega),
              CharTwoField16.add_zero]
      rw [hc]
      exact mul_ne_zeroF h ih

/-- A common scalar on the input coefficients persists under translation. -/
theorem shifted_scale_of_coeff (c d : Nat → F) (a t : F) (n : Nat)
    (hcoeff : ∀ i, i < n → a *F c i = d i) (j : Nat) :
    a *F coeff (shifted c t n) j = coeff (shifted d t n) j := by
  induction n with
  | zero =>
    change a *F zF = zF
    exact CharTwoField16.mul_zero _
  | succ n ih =>
    rw [shifted_step_coeff, shifted_step_coeff d, CharTwoField16.left_distrib,
        ih (fun i hi => hcoeff i (by omega)), ← CharTwoField16.mul_assoc,
        hcoeff n (by omega)]

theorem count_zero_add_map (xs : List F) (u : F) :
    (xs.map (fun x => x +F u)).count zF = xs.count u := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, List.count_cons, List.count_cons, ih]
    simp only [beq_iff_eq, add_eq_zero_iffF]

theorem shifted_prodLin_at_one_of_scaled (xs : List F) (c : Nat → F) (a : F)
    (ha : a ≠ zF) (hlen : xs.length ≤ 23)
    (hcoeff : ∀ i, i ≤ 23 → a *F c i = coeff (prodLin xs) i)
    (j : Nat) (hj : j < xs.count oF) :
    coeff (shifted c oF 24) j = zF := by
  apply (mul_eq_zeroF (a := a) _).resolve_left ha
  have hh : j < (xs.map (fun x => x +F oF)).count zF := by
    rw [count_zero_add_map]
    exact hj
  rw [shifted_scale_of_coeff c (fun k => coeff (prodLin xs) k) a oF 24
        (fun i hi => hcoeff i (by omega)), shifted_prodLin xs oF hlen]
  exact prodLin_below_count_zero _ _ hh

end Arc146Proof
