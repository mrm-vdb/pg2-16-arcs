import LinearSystem

/-!
Projective changes of chart from a linear system.

Write D = Y + tX for the chosen horizon equation. Outside that horizon
our two coordinates are X/D and Z/D. The point at infinity of the family
of lines with equation X + uZ + kD = 0 is independent of k.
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

private theorem full_list_perm {α : Type} (xs ys : List α)
    (h : ys.Nodup) (hs : ∀ a ∈ ys, a ∈ xs) (hl : xs.length = ys.length) :
    xs.Perm ys := by
  classical
  induction ys generalizing xs with
  | nil =>
    rw [List.eq_nil_of_length_eq_zero hl]
  | cons y ys ih =>
    obtain ⟨hy, hn⟩ := List.nodup_cons.mp h
    have hm := hs y (by simp)
    refine (List.perm_cons_erase hm).trans (List.Perm.cons y (ih _ hn ?_ ?_))
    · intro a ha
      have ne : a ≠ y := by rintro rfl; exact hy ha
      exact (List.mem_erase_of_ne ne).mpr (hs a (by simp [ha]))
    · rw [List.length_erase_of_mem hm, hl, List.length_cons, Nat.add_sub_cancel]

private theorem another_point (S : FinitePlane Point Line) (P : Point) (L : Line) :
    ∃ Q, S.incident Q L = true ∧ Q ≠ P := by
  classical
  let ps := S.points.filter (fun p => S.incident p L)
  have hl : ps.length = 17 := S.lineSize L
  have hn : ps.Nodup := S.nodup.sublist List.filter_sublist
  have hm : ∀ p ∈ ps, S.incident p L = true := fun _ h => (List.mem_filter.mp h).2
  revert hl hn hm
  generalize ps = xs
  intro hl hn hm
  match xs with
  | [] => simp at hl
  | [_] => simp at hl
  | a :: b :: xs =>
    by_cases h : a = P
    · refine ⟨b, hm b (by simp), ?_⟩
      intro he
      exact (List.nodup_cons.mp hn).1 (by simp [h,he])
    · exact ⟨a, hm a (by simp), h⟩

private theorem join_eq (G : Plane Point Line) {p q : Point} {L K : Line}
    (hne : p ≠ q) (hpl : G.incident p L = true) (hql : G.incident q L = true)
    (hpk : G.incident p K = true) (hqk : G.incident q K = true) : L = K := by
  obtain ⟨_, _, _, h⟩ := G.join p q hne
  exact (h L hpl hql).trans (h K hpk hqk).symm

private theorem unique_intersection (G : Plane Point Line) (L K : Line) (hne : L ≠ K) :
    ∃ q, ∀ p, G.incident p L = true ∧ G.incident p K = true ↔ p = q := by
  classical
  have hl := G.meet_left L K hne
  have hk := G.meet_right L K hne
  refine ⟨G.meetPt L K, fun p => ⟨?_, ?_⟩⟩
  · rintro ⟨hpl,hpk⟩
    exact Classical.byContradiction fun h => hne (join_eq G h hpl hl hpk hk)
  · rintro rfl
    exact ⟨hl, hk⟩

private theorem ratio_eq (x d a : F) (hd : d ≠ zF) :
    x *F CharTwoField16.inv d = a ↔ x = a *F d := by
  constructor
  · intro h
    rw [← h, CharTwoField16.mul_assoc, inv_mul_cancelF hd, CharTwoField16.mul_one]
  · intro h
    rw [h, CharTwoField16.mul_assoc, CharTwoField16.mul_inv_cancel _ hd,
        CharTwoField16.mul_one]

private theorem mul_cancel_of_ne {x a b : F} (hx : x ≠ zF)
    (he : a *F x = b *F x) : a = b := by
  have h := (ratio_eq (a *F x) x b hx).mpr he
  rwa [CharTwoField16.mul_assoc, CharTwoField16.mul_inv_cancel _ hx,
       CharTwoField16.mul_one] at h

private theorem inverse_chart (x y t a : F) (ha : a ≠ zF) :
    y +F (CharTwoField16.inv a +F t) *F x = zF ↔
      x +F a *F (y +F t *F x) = zF := by
  rw [right_distribF, CharTwoField16.add_comm (CharTwoField16.inv a *F x),
      ← CharTwoField16.add_assoc, add_eq_zero_iffF, add_eq_zero_iffF,
      CharTwoField16.mul_comm a, ← ratio_eq _ _ _ ha,
      CharTwoField16.mul_comm x, eq_comm]


/-- The projective lines of the chart exist since X + uZ does not
    vanish identically on the horizon. -/
private theorem chart_for_horizon
    (G : Plane Point Line) (W : LinearSystem F G) {P : Point} {I O U : Line}
    (B : Basis G W P I O U) (H : Line) (D : Point → F)
    (hword : W.word D) (hH : ∀ p, G.incident p H = true ↔ D p = zF)
    (hP : D P = zF) (hother : ∃ q, D q = zF ∧ B.X q ≠ zF)
    (horigin : ∀ p, B.X p = zF → D p = zF → p = P)
    (axis : F → Line)
    (haxis : ∀ a p, G.incident p (axis a) = true ↔ B.X p +F a *F D p = zF) :
    Nonempty (Chart G P H axis) := by
  classical
  have hw : ∀ u : F, ∃ q, D q = zF ∧ B.X q +F u *F B.Z q ≠ zF := by
    intro u
    by_cases hu : u = zF
    · obtain ⟨q,hq,hx⟩ := hother
      exact ⟨q,hq,by rwa [hu, zero_mulF, CharTwoField16.add_zero]⟩
    · refine ⟨P,hP,?_⟩
      rw [B.px, zero_addF]
      exact mul_ne_zeroF hu B.pz
  -- For direction u intersect the horizon with X + uZ = 0.
  have hd : ∀ u : F, ∃ q, ∀ p,
      D p = zF ∧ B.X p +F u *F B.Z p = zF ↔ p = q := by
    intro u
    obtain ⟨r, hr, hne⟩ := hw u
    obtain ⟨K, hK⟩ := W.lines _ (W.add _ _ B.hx (W.scale u _ B.hz)) ⟨r,hne⟩
    have ne : H ≠ K := by
      intro he
      have hh := (hH r).mpr hr
      rw [he] at hh
      exact hne ((hK r).mp hh)
    obtain ⟨q,hq⟩ := unique_intersection G H K ne
    refine ⟨q, fun p => ?_⟩
    rw [← hq p, hH, hK]
  obtain ⟨dir,hd⟩ := Classical.axiomOfChoice hd
  have hdir (a : F) := (hd a (dir a)).mpr rfl
  have hp0 : dir zF = P := by
    symm
    apply (hd zF P).mp
    exact ⟨hP,by rw [B.px, zero_mulF, zero_addF]⟩
  have inj : ∀ a b, dir a = dir b → a = b := by
    intro a b he
    have ha := hdir a
    have hb := (hd b (dir a)).mpr he
    have hxa := add_eq_zero_iffF.mp ha.2
    have hxb := add_eq_zero_iffF.mp hb.2
    have hn : B.Z (dir a) ≠ zF := by
      intro hz
      rw [hz, CharTwoField16.mul_zero] at hxa
      have heq := horigin _ hxa ha.1
      rw [heq] at hz
      exact B.pz hz
    exact mul_cancel_of_ne hn (hxa.symm.trans hxb)
  let xy := fun p => (B.X p *F CharTwoField16.inv (D p),
                      B.Z p *F CharTwoField16.inv (D p))
  -- For D ≠ 0, divide through by D. For D = 0 the intersection
  -- consists precisely of the chosen point at infinity.
  have affine : ∀ u k p,
      (B.X p +F u *F B.Z p) +F k *F D p = zF ↔
      (G.incident p H = true ∧ p = dir u) ∨
      (G.incident p H = false ∧ (xy p).1 +F u *F (xy p).2 = k) := by
    intro u k p
    rw [Bool.eq_false_iff, ne_eq, hH]
    by_cases hd0 : D p = zF
    · rw [← hd u p]
      simp [hd0, CharTwoField16.mul_zero, CharTwoField16.add_zero]
    · simp only [hd0, false_and, not_false_eq_true, true_and, false_or, xy]
      rw [← CharTwoField16.mul_assoc, ← right_distribF, ratio_eq _ _ _ hd0,
          add_eq_zero_iffF]
  refine ⟨⟨xy,dir,inj,fun a => (hH _).mpr (hdir a).1,?_,?_⟩⟩
  · intro p a
    rw [haxis]
    simpa only [zero_mulF, CharTwoField16.add_zero, hp0] using affine zF a p
  · intro u k
    obtain ⟨r,hr,hne⟩ := hw u
    have hv : (B.X r +F u *F B.Z r) +F k *F D r ≠ zF := by
      rwa [hr, CharTwoField16.mul_zero, CharTwoField16.add_zero]
    obtain ⟨L,hL⟩ := W.lines _
      (W.add _ _ (W.add _ _ B.hx (W.scale u _ B.hz)) (W.scale k _ hword)) ⟨r,hv⟩
    exact ⟨L,fun p => (hL p).trans (affine u k p)⟩


/-- The projective pencil attached to a basis of the linear system,
    together with its affine charts. This construction is independent
    of any candidate arc and the choice of its points. -/
theorem exists_frame (S : FinitePlane Point Line) (W : LinearSystem F S.toPlane)
    (P : Point) (I O U : Line) (B : Basis S.toPlane W P I O U) :
    Nonempty (Frame F S.toPlane P I O U) := by
  classical
  let D := fun (t : F) (p : Point) => B.Y p +F t *F B.X p
  have hw (t : F) : W.word (D t) := W.add _ _ B.hy (W.scale t _ B.hx)
  have hp (t : F) : D t P = zF := by
    simp only [D, B.px, B.py, CharTwoField16.mul_zero, CharTwoField16.add_zero]
  have horigin (t : F) (p : Point) (hx : B.X p = zF) (hd : D t p = zF) : p = P := by
    apply B.origin p hx
    simpa only [D, hx, CharTwoField16.mul_zero, CharTwoField16.add_zero] using hd
  -- B.witness rules out an identically zero member of the pencil.
  have ex (t : F) : ∃ L, ∀ p, S.incident p L = true ↔ D t p = zF := by
    obtain ⟨p,hx,hy⟩ := B.witness
    apply W.lines _ (hw t)
    exact ⟨p,by simpa only [D, hx, CharTwoField16.mul_zero,
      CharTwoField16.add_zero] using hy⟩
  obtain ⟨lin,hl⟩ := Classical.axiomOfChoice ex
  have hpL (t : F) : S.incident P (lin t) = true := (hl t P).mpr (hp t)
  have witness (t : F) : ∃ q, D t q = zF ∧ B.X q ≠ zF := by
    obtain ⟨q,hq,hn⟩ := another_point S P (lin t)
    have hd := (hl t q).mp hq
    exact ⟨q,hd,fun hx => hn (horigin t q hx hd)⟩
  have different (t : F) : lin t ≠ O := by
    intro he
    obtain ⟨q,hd,hx⟩ := witness t
    have hq := (hl t q).mpr hd
    rw [he] at hq
    exact hx ((B.vert q).mp hq)
  have inj (s t : F) (he : lin s = lin t) : s = t := by
    obtain ⟨q,hd,hx⟩ := witness s
    have hq := (hl s q).mpr hd
    rw [he] at hq
    have hd' := (hl t q).mp hq
    exact mul_cancel_of_ne hx ((add_eq_zero_iffF.mp hd).symm.trans
      (add_eq_zero_iffF.mp hd'))
  have same (t : F) (K : Line) (hk : ∀ p, S.incident p K = true ↔ D t p = zF) :
      lin t = K := by
    obtain ⟨q,hq,hne⟩ := another_point S P (lin t)
    exact join_eq S.toPlane (Ne.symm hne) (hpL t) hq
      ((hk P).mpr (hp t)) ((hk q).mpr ((hl t q).mp hq))
  have h0 : lin zF = I := by
    apply same
    intro p
    simp only [D, zero_mulF, CharTwoField16.add_zero, B.hor]
  have h1 : lin oF = U := by
    apply same
    intro p
    simp only [D, one_mulF, B.diag]
  have hperm : (S.toPlane.pencil P).Perm (O :: (elems).map lin) := by
    apply full_list_perm
    · apply List.nodup_cons.mpr
      constructor
      · intro hm
        obtain ⟨t,_,he⟩ := List.mem_map.mp hm
        exact different t he
      · apply List.pairwise_map.mpr
        exact List.Pairwise.imp (fun {s t} h he => h (inj s t he)) CharTwoField16.elems_nodup
    · intro L hm
      apply (S.toPlane.mem_pencil P L).mpr
      rcases List.mem_cons.mp hm with he | hm
      · rw [he]; exact (B.vert P).mpr B.px
      · obtain ⟨t,_,rfl⟩ := List.mem_map.mp hm
        exact hpL t
    · have hn : (S.toPlane.pencil P).length = 17 := S.pencilSize P
      rw [hn, List.length_cons, List.length_map, CharTwoField16.elems_len]
  refine ⟨⟨lin,h0,h1,hperm,fun t => Classical.choice ?_⟩⟩
  refine chart_for_horizon S.toPlane W B _ (D t) (hw t) (hl t) (hp t)
    (witness t) (horigin t) _ ?_
  intro a p
  by_cases ha : a = zF
  · simp only [ha, ite_true, B.vert, zero_mulF, CharTwoField16.add_zero]
  · simp only [ha, ite_false, hl, D]
    exact inverse_chart _ _ _ _ ha

end PlaneBound
