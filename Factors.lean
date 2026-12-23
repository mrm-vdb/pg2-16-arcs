import Algebra

/-! Projection factorization over a characteristic-two field of order 16.
The hypotheses below use only the multiplicities of projected coordinates. -/
namespace Arc146Proof
variable {F : Type} [CharTwoField16 F]
attribute [local instance] CharTwoField16.decEq
local infixl:65 " +F " => CharTwoField16.add
local infixl:70 " *F " => CharTwoField16.mul
local notation "zF" => (CharTwoField16.zero : F)
local notation "oF" => (CharTwoField16.one : F)
local notation "allF" => (CharTwoField16.elems : List F)

theorem prodLin_monic (xs : List F) : coeff (prodLin xs) xs.length = oF := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [prodLin, List.length_cons, coeff_pmul_linFac_succ, ih,
        DegLE_prodLin xs (xs.length + 1) (by omega), CharTwoField16.mul_zero, zero_addF]

theorem prodLin_root {xs : List F} {a : F} (h : a ∈ xs) :
    peval (prodLin xs) a = zF := by
  induction xs with
  | nil => simp at h
  | cons b xs ih =>
    rw [prodLin, peval_pmul, peval_linFac]
    rcases List.mem_cons.mp h with h | h
    · rw [h, CharTwoField16.add_self, zero_mulF]
    · rw [ih h, CharTwoField16.mul_zero]

private theorem Xpow_above (k i : Nat) (hi : k < i) :
    coeff (ppow pX k) i = zF := by
  induction k generalizing i with
  | zero => cases i with
    | zero => omega
    | succ i => rfl
  | succ k ih =>
    cases i with
    | zero => omega
    | succ i =>
      rw [ppow, pmul_X_left]
      exact ih i (by omega)

private theorem Xpow_lead (k : Nat) : coeff (ppow pX k) k = oF := by
  induction k with
  | zero => rfl
  | succ k ih => rw [ppow, pmul_X_left, ih]

theorem prodLin_elems :
    EqP (prodLin allF) pT16pT := by
  have hn : (allF).length = 16 := CharTwoField16.elems_len
  have hg : DegLE (padd (prodLin allF) pT16pT) 15 := by
    intro i hi
    rw [pT16pT, coeff_padd, coeff_padd]
    have hx : coeff pX i = zF := by
      have hh : DegLE (pX : Poly F) 1 := DegLE_linFac zF
      exact hh i (by omega)
    rw [hx, CharTwoField16.add_zero]
    by_cases he : i = 16
    · have hlead := prodLin_monic allF
      rw [hn] at hlead
      rw [he, hlead, Xpow_lead, CharTwoField16.add_self]
    · rw [DegLE_prodLin allF i (by omega), Xpow_above 16 i (by omega), zero_addF]
  have hr : ∀ a ∈ allF, peval (padd (prodLin allF) pT16pT) a = zF := by
    intro a ha
    rw [peval_padd, prodLin_root ha, zero_addF, pT16pT, peval_padd, peval_ppow,
        peval_pX, fpow_16_eq_self, CharTwoField16.add_self]
  have hz := deg_root_bound hg CharTwoField16.elems_nodup (by omega) hr
  intro i
  apply add_eq_zero_iffF.mp
  rw [← coeff_padd, hz]
  simp [coeff]

private theorem pmul_pscale_formula (a : F) (p q : Poly F) :
    EqP (pmul (pscale a p) q) (pscale a (pmul p q)) := by
  induction p with
  | nil => exact EqP_refl []
  | cons b p ih =>
    intro i
    rw [pscale, pmul, coeff_padd, coeff_pscale, coeff_pscale, pmul, coeff_padd,
      coeff_pscale, CharTwoField16.left_distrib, CharTwoField16.mul_assoc]
    cases i with
    | zero => simp [coeff, CharTwoField16.mul_zero]
    | succ i =>
      have hh := ih i
      rw [coeff_pscale] at hh
      change _ +F coeff (pmul (pscale a p) q) i = _ +F a *F coeff (pmul p q) i
      rw [hh]

private theorem pmul_shift_formula (p q : Poly F) :
    EqP (pmul (zF :: p) q) (zF :: pmul p q) := by
  intro i
  rw [pmul, coeff_padd, coeff_pscale, zero_mulF, zero_addF]

private theorem pmul_linFac_formula (a : F) (p : Poly F) :
    EqP (pmul (linFac a) p) (padd (pscale a p) (zF :: p)) := by
  intro i
  rw [coeff_padd, coeff_pscale]
  cases i with
  | zero => rw [coeff_pmul_linFac_zero]; simp [coeff, CharTwoField16.add_zero]
  | succ i => exact coeff_pmul_linFac_succ a p i

theorem pmul_linFac_assoc (a : F) (p q : Poly F) :
    EqP (pmul (pmul (linFac a) p) q) (pmul (linFac a) (pmul p q)) := by
  intro i
  rw [coeff_pmul_congr (pmul_linFac_formula a p) (EqP_refl q) i,
      pmul_add_left, coeff_padd, pmul_pscale_formula, pmul_shift_formula,
      pmul_linFac_formula a (pmul p q) i, coeff_padd]

theorem prodLin_append (xs ys : List F) :
    EqP (prodLin (xs ++ ys)) (pmul (prodLin xs) (prodLin ys)) := by
  induction xs with
  | nil => exact EqP_symm (pmul_one_left _)
  | cons a xs ih =>
    simp only [List.cons_append, prodLin]
    exact EqP_trans (coeff_pmul_congr (EqP_refl _) ih)
      (EqP_symm (pmul_linFac_assoc _ _ _))

private theorem linFac_comm (a b : F) :
    EqP (pmul (linFac a) (linFac b)) (pmul (linFac b) (linFac a)) := by
  intro i
  cases i with
  | zero =>
    rw [coeff_pmul_linFac_zero, coeff_pmul_linFac_zero]
    exact CharTwoField16.mul_comm a b
  | succ i =>
    rw [coeff_pmul_linFac_succ, coeff_pmul_linFac_succ]
    cases i with
    | zero => simp [linFac, coeff, CharTwoField16.mul_one, CharTwoField16.add_comm]
    | succ i => simp [linFac, coeff, CharTwoField16.mul_zero, zero_addF]

theorem prodLin_perm {xs ys : List F} (h : xs.Perm ys) :
    EqP (prodLin xs) (prodLin ys) := by
  induction h with
  | nil => exact EqP_refl _
  | cons a h ih => exact coeff_pmul_congr (EqP_refl (linFac a)) ih
  | swap a b xs =>
    simp only [prodLin]
    exact EqP_trans (EqP_symm (pmul_linFac_assoc _ _ _))
      (EqP_trans (coeff_pmul_congr (linFac_comm _ _) (EqP_refl _))
        (pmul_linFac_assoc _ _ _))
  | trans _ _ ih1 ih2 => exact EqP_trans ih1 ih2

def fieldBlocks (F : Type) [CharTwoField16 F] : Nat → List F
  | 0 => []
  | k+1 => CharTwoField16.elems ++ fieldBlocks F k

theorem fieldBlocks_len (k : Nat) : (fieldBlocks F k).length = 16*k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [fieldBlocks, List.length_append, CharTwoField16.elems_len, ih]
    omega

theorem prodLin_fieldBlocks (k : Nat) :
    EqP (prodLin (fieldBlocks F k)) (ppow pT16pT k) := by
  induction k with
  | zero => exact EqP_refl pOne
  | succ k ih =>
    rw [fieldBlocks, ppow]
    exact EqP_trans (prodLin_append _ _) (coeff_pmul_congr prodLin_elems ih)

private theorem count_one_nodup (a : F) (xs : List F)
    (hnd : xs.Nodup) (ha : a ∈ xs) : xs.count a = 1 := by
  induction xs with
  | nil => simp at ha
  | cons b xs ih =>
    obtain ⟨hb, hxs⟩ := List.nodup_cons.mp hnd
    rw [List.count_cons]
    by_cases h : b = a
    · subst b
      rw [List.count_eq_zero_of_not_mem hb]
      simp
    · have hax : a ∈ xs := (List.mem_cons.mp ha).resolve_left (Ne.symm h)
      rw [ih hxs hax]
      simp [h]

theorem fieldBlocks_count (k : Nat) (a : F) : (fieldBlocks F k).count a = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [fieldBlocks, List.count_append, ih, count_one_nodup a allF
          CharTwoField16.elems_nodup (CharTwoField16.elems_mem a)]
    omega

theorem perm_append_of_count_le (xs ys : List F)
    (h : ∀ a : F, ys.count a ≤ xs.count a) : ∃ zs, xs.Perm (ys ++ zs) := by
  induction ys generalizing xs with
  | nil => exact ⟨xs, List.Perm.refl _⟩
  | cons b ys ih =>
    have hb : b ∈ xs := List.count_pos_iff.mp (by
      have hh := h b
      rw [List.count_cons] at hh
      simp only [beq_self_eq_true, ite_true] at hh
      omega)
    have h' : ∀ a : F, ys.count a ≤ (xs.erase b).count a := by
      intro a
      have hh := h a
      rw [List.count_cons] at hh
      rw [List.count_erase]
      omega
    obtain ⟨zs, hz⟩ := ih (xs.erase b) h'
    exact ⟨zs, (List.perm_cons_erase hb).trans (hz.cons b)⟩

theorem prodLin_factor_of_count (xs : List F) (k d : Nat)
    (h : ∀ a : F, k ≤ xs.count a) (hlen : xs.length ≤ 16*k + d) :
    ∃ q : Poly F, DegLE q d ∧ EqP (prodLin xs) (pmul q (ppow pT16pT k)) := by
  obtain ⟨zs, hz⟩ := perm_append_of_count_le xs (fieldBlocks F k)
    (fun a => by rw [fieldBlocks_count]; exact h a)
  have hl := hz.length_eq
  rw [List.length_append, fieldBlocks_len] at hl
  refine ⟨prodLin zs, DegLE_mono (DegLE_prodLin zs) (by omega), ?_⟩
  exact EqP_trans (prodLin_perm (hz.trans List.perm_append_comm))
    (EqP_trans (prodLin_append _ _) (coeff_pmul_congr (EqP_refl _) (prodLin_fieldBlocks k)))

/-- Exact factorization, retaining the chosen residual roots in the given order. -/
theorem prodLin_factor_exact (xs ys : List F) (k : Nat)
    (h : ∀ a : F, xs.count a = k + ys.count a) :
    EqP (prodLin xs) (pmul (prodLin ys) (ppow pT16pT k)) := by
  have hp : xs.Perm (ys ++ fieldBlocks F k) := by
    apply List.perm_iff_count.mpr
    intro a
    rw [List.count_append, fieldBlocks_count, h, Nat.add_comm]
  exact EqP_trans (prodLin_perm hp)
    (EqP_trans (prodLin_append _ _) (coeff_pmul_congr (EqP_refl _) (prodLin_fieldBlocks k)))

theorem count_image_eq_filter (pts : List (F × F)) (g : F × F → F) (a : F) :
    (pts.map g).count a = (pts.filter (fun p => g p == a)).length := by
  induction pts with
  | nil => rfl
  | cons p pts ih =>
    rw [List.map_cons, List.count_cons, List.filter_cons, ih]
    split <;> simp_all

theorem projected_good_of_counts (pts : List (F × F)) (e : Nat) (rs : List F)
    (hc : pts.length + e = 119)
    (h : ∀ u ∈ rs, ∀ a : F, 7 ≤
      (pts.filter (fun p => (p.1 +F u *F p.2) == a)).length) :
    ∀ u ∈ rs, ∃ q : Poly F, DegLE q (7-e) ∧
        EqP (projected pts u) (pmul q (ppow pT16pT 7)) := by
  intro u hu
  unfold projected
  apply prodLin_factor_of_count
  · intro a
    rw [count_image_eq_filter]
    simpa only [one_mulF] using h u hu a
  · rw [List.length_map]
    omega

theorem projected_vert_of_counts (pts : List (F × F)) (e : Nat)
    (hc : pts.length + e = 119)
    (h : ∀ a : F, 6 ≤ (pts.filter (fun p => p.1 == a)).length) :
    ∃ v : Poly F, DegLE v (23-e) ∧
        EqP (projected pts zF) (pmul v (ppow pT16pT 6)) := by
  unfold projected
  apply prodLin_factor_of_count
  · intro a
    rw [count_image_eq_filter]
    simpa only [one_mulF, zero_mulF, CharTwoField16.add_zero] using h a
  · rw [List.length_map]
    omega

theorem projected_vert_exact (pts : List (F × F)) (ys : List F)
    (h : ∀ a : F, (pts.filter (fun p => p.1 == a)).length = 6 + ys.count a) :
    EqP (projected pts zF) (pmul (prodLin ys) (ppow pT16pT 6)) := by
  unfold projected
  apply prodLin_factor_exact
  intro a
  rw [count_image_eq_filter]
  simpa only [one_mulF, zero_mulF, CharTwoField16.add_zero] using h a

/-- The vertical residual may be exhibited by a permutation instead of counts. -/
theorem projected_vert_of_perm (pts : List (F × F)) (xs : List F)
    (h : (pts.map Prod.fst).Perm (xs ++ fieldBlocks F 6)) :
    EqP (projected pts zF) (pmul (prodLin xs) (ppow pT16pT 6)) := by
  apply projected_vert_exact
  intro a
  rw [← count_image_eq_filter pts Prod.fst a, List.perm_iff_count.mp h a,
      List.count_append, fieldBlocks_count, Nat.add_comm]

/-- A witness for the vertical residual together with its degree and the factorization. -/
theorem projected_vert_residual (pts : List (F × F)) (e : Nat)
    (hc : pts.length + e = 119)
    (h : ∀ a : F, 6 ≤ (pts.filter (fun p => p.1 == a)).length) :
    ∃ xs : List F, (pts.map Prod.fst).Perm (xs ++ fieldBlocks F 6) ∧
        xs.length + e = 23 ∧ DegLE (prodLin xs) (23-e) ∧
        EqP (projected pts zF) (pmul (prodLin xs) (ppow pT16pT 6)) := by
  obtain ⟨xs, hp⟩ := perm_append_of_count_le (pts.map Prod.fst) (fieldBlocks F 6)
    (fun a => by rw [fieldBlocks_count, count_image_eq_filter]; exact h a)
  have he := hp.length_eq
  rw [List.length_map, List.length_append, fieldBlocks_len] at he
  have hv := hp.trans List.perm_append_comm
  exact ⟨xs, hv, by omega, DegLE_mono (DegLE_prodLin xs) (by omega),
    projected_vert_of_perm pts xs hv⟩

end Arc146Proof
