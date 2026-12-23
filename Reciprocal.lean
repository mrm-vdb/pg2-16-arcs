import Plane

/-!
Reversing the coefficients of a product of linear factors.
A zero root disappears under inversion. Conversely padding the degree
before reversal adds zero roots. The proof uses no restriction on the
size of the input list, apart from the final degree-23 specialization.
-/

namespace Arc146Proof
variable {F : Type} [CharTwoField16 F]
attribute [local instance] CharTwoField16.decEq
local infixl:65 " +F " => CharTwoField16.add
local infixl:70 " *F " => CharTwoField16.mul
local notation "zF" => (CharTwoField16.zero : F)
local notation "oF" => (CharTwoField16.one : F)

private def revRoots (ys : List F) : List F :=
  (ys.filter (fun x => x != zF)).map CharTwoField16.inv

private theorem revRoots_len (ys : List F) : (revRoots ys).length ≤ ys.length := by
  rw [revRoots, List.length_map]
  exact List.length_filter_le _ _

private theorem revRoots_cons {a : F} (ha : a ≠ zF) (ys : List F) :
    revRoots (a :: ys) = CharTwoField16.inv a :: revRoots ys := by
  simp [revRoots, ha]

private theorem revRoots_zero (ys : List F) :
    revRoots (zF :: ys) = revRoots ys := by
  simp [revRoots]

private theorem inv_nz {a : F} (ha : a ≠ zF) : CharTwoField16.inv a ≠ zF := by
  intro he
  have hc := inv_mul_cancelF ha
  rw [he, zero_mulF] at hc
  exact CharTwoField16.zero_ne_one hc

private theorem inv_twice {a : F} (ha : a ≠ zF) :
    CharTwoField16.inv (CharTwoField16.inv a) = a := by
  have h := inv_mul_cancelF (inv_nz ha)
  calc
    _ = CharTwoField16.inv (CharTwoField16.inv a) *F
          (CharTwoField16.inv a *F a) := by
      rw [inv_mul_cancelF ha, CharTwoField16.mul_one]
    _ = a := by rw [← CharTwoField16.mul_assoc, h, one_mulF]

private theorem inv_eq_iff {x a : F} (hx : x ≠ zF) (ha : a ≠ zF) :
    CharTwoField16.inv x = a ↔ x = CharTwoField16.inv a := by
  constructor
  · intro h
    rw [← h, inv_twice hx]
  · intro h
    rw [h, inv_twice ha]

private theorem revRoots_count (xs : List F) (a : F) :
    (revRoots xs).count a = if a = zF then 0 else xs.count (CharTwoField16.inv a) := by
  induction xs with
  | nil => simp [revRoots]
  | cons x xs ih =>
    by_cases hx : x = zF
    · subst x
      rw [revRoots_zero, ih]
      by_cases ha : a = zF
      · simp [ha]
      · simp [ha, Ne.symm (inv_nz ha)]
    · rw [revRoots_cons hx, List.count_cons, ih]
      by_cases ha : a = zF
      · simp [ha, inv_nz hx]
      · simp [ha, List.count_cons, inv_eq_iff hx ha]

/-- In the reciprocal list the zero multiplicity is exactly the padding,
    and all other multiplicities are obtained by inversion. -/
theorem invlist_count (xs : List F) (b : Nat) (a : F) :
    (List.replicate b zF ++ (xs.filter (fun x => x != zF)).map CharTwoField16.inv).count a =
      if a = zF then b else xs.count (CharTwoField16.inv a) := by
  change (List.replicate b zF ++ revRoots xs).count a = _
  rw [List.count_append, revRoots_count]
  by_cases ha : a = zF
  · simp [ha]
  · have hn : a ∉ List.replicate b zF := by simp [ha]
    simp [ha, List.count_eq_zero_of_not_mem hn]

private theorem inv_mul_scale {a : F} (ha : a ≠ zF) (s x : F) :
    (CharTwoField16.inv a *F s) *F (a *F x) = s *F x := by
  rw [CharTwoField16.mul_assoc, mul_left_commF s a,
      ← CharTwoField16.mul_assoc, inv_mul_cancelF ha, one_mulF]

private theorem revRoots_coeff (ys : List F) :
    ∃ s : F, s ≠ zF ∧ ∀ i j : Nat, i + j = ys.length →
      s *F coeff (prodLin ys) i = coeff (prodLin (revRoots ys)) j := by
  induction ys with
  | nil =>
    refine ⟨oF, Ne.symm CharTwoField16.zero_ne_one, ?_⟩
    intro i j h
    rw [List.length_nil] at h
    rw [show i = 0 by omega, show j = 0 by omega, one_mulF]
    rfl
  | cons a ys ih =>
    obtain ⟨s, hs, h⟩ := ih
    have hlen := revRoots_len ys
    by_cases ha : a = zF
    · subst a
      refine ⟨s, hs, ?_⟩
      intro i j hij
      rw [List.length_cons] at hij
      rw [revRoots_zero, prodLin]
      cases i with
      | zero =>
        rw [coeff_pmul_linFac_zero, zero_mulF, CharTwoField16.mul_zero,
            DegLE_prodLin (revRoots ys) j (by omega)]
      | succ i =>
        rw [coeff_pmul_linFac_succ, zero_mulF, zero_addF]
        exact h i j (by omega)
    · refine ⟨CharTwoField16.inv a *F s, mul_ne_zeroF (inv_nz ha) hs, ?_⟩
      intro i j hij
      rw [List.length_cons] at hij
      rw [revRoots_cons ha, prodLin, prodLin]
      cases i with
      | zero =>
        cases j with
        | zero => omega
        | succ j =>
          rw [coeff_pmul_linFac_zero, inv_mul_scale ha, coeff_pmul_linFac_succ,
              DegLE_prodLin (revRoots ys) (j + 1) (by omega),
              CharTwoField16.mul_zero, zero_addF]
          exact h 0 j (by omega)
      | succ i =>
        rw [coeff_pmul_linFac_succ]
        cases j with
        | zero =>
          rw [DegLE_prodLin ys (i + 1) (by omega), CharTwoField16.mul_zero,
              zero_addF, CharTwoField16.mul_assoc, h i 0 (by omega),
              coeff_pmul_linFac_zero]
        | succ j =>
          rw [CharTwoField16.left_distrib, inv_mul_scale ha,
              CharTwoField16.mul_assoc, h (i + 1) j (by omega),
              h i (j + 1) (by omega), coeff_pmul_linFac_succ,
              CharTwoField16.add_comm]

/-- Reverse with an arbitrary amount of degree padding. -/
theorem prodLin_reciprocal_general (ys : List F) (b : Nat) :
    ∃ s : F, s ≠ zF ∧ ∀ i j : Nat, i + j = ys.length + b →
      s *F coeff (prodLin ys) i =
        coeff (prodLin (List.replicate b zF ++
          (ys.filter (fun x => x != zF)).map CharTwoField16.inv)) j := by
  induction b with
  | zero =>
    simpa only [List.replicate_zero, List.nil_append, Nat.add_zero, revRoots]
      using revRoots_coeff ys
  | succ b ih =>
    obtain ⟨s, hs, h⟩ := ih
    refine ⟨s, hs, ?_⟩
    intro i j hij
    rw [List.replicate_succ, List.cons_append, prodLin]
    cases j with
    | zero =>
      rw [coeff_pmul_linFac_zero, zero_mulF, DegLE_prodLin ys i (by omega),
          CharTwoField16.mul_zero]
    | succ j =>
      rw [coeff_pmul_linFac_succ, zero_mulF, zero_addF]
      exact h i j (by omega)

/-- Degree 23, indexed in the order used for the pencil coefficients. -/
theorem prodLin_reciprocal (ys : List F) (b : Nat) (h : ys.length + b = 23) :
    ∃ scale : F, scale ≠ zF ∧ ∀ i, i ≤ 23 →
      scale *F coeff (prodLin ys) i =
        coeff (prodLin (List.replicate b zF ++
          (ys.filter (fun x => x != zF)).map CharTwoField16.inv)) (23-i) := by
  obtain ⟨s, hs, e⟩ := prodLin_reciprocal_general ys b
  exact ⟨s, hs, fun i hi => e i (23-i) (by omega)⟩

end Arc146Proof

