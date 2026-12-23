import Frames
import ShiftProduct
import Reciprocal

open Arc146Proof Arc146Incidence
namespace PlaneBound
variable {F Point Line : Type} [CharTwoField16 F]
attribute [local instance] CharTwoField16.decEq
local infixl:65 " +F " => CharTwoField16.add
local infixl:70 " *F " => CharTwoField16.mul
local notation "zF" => (CharTwoField16.zero : F)
local notation "oF" => (CharTwoField16.one : F)

local notation "elems" => (CharTwoField16.elems : List F)

theorem split_line [DecidableEq Point] {G : Plane Point Line} {B : List Point} (hB : B.Nodup)
    {H L : Line} (Q : Point) (hq : G.incident Q H = true)
    (xy : Point → F × F) (g : F × F → F) (a : F)
    (h : ∀ X, G.incident X L = true ↔
      (G.incident X H = true ∧ X = Q) ∨ (G.incident X H = false ∧ g (xy X) = a)) :
    (G.ptsOfBOn B L).length = (if Q ∈ B then 1 else 0) +
      (((B.filter (fun X => !G.incident X H)).map xy).filter (fun p => g p == a)).length := by
  unfold Plane.ptsOfBOn
  induction B with
  | nil => simp
  | cons X B ih =>
    obtain ⟨hx,hb⟩ := List.nodup_cons.mp hB
    specialize ih hb
    by_cases hq' : X = Q
    · subst X
      have hh := (h Q).mpr (.inl ⟨hq,rfl⟩)
      simp [hh,hq,ih,hx,Nat.add_comm]
    have hn := Ne.symm hq'
    cases hh : G.incident X H with
    | true =>
      have hL : G.incident X L = false := by simpa [hh,hq'] using h X
      simp [hL,hh,hn,ih]
    | false =>
      by_cases hg : g (xy X) = a
      · have hL := (h X).mpr (.inr ⟨hh,hg⟩)
        simp [hL,hh,hn,ih,hg,Nat.add_assoc]
      · have hL : G.incident X L = false := by simpa [hh,hg] using h X
        simp [hL,hh,hn,ih,hg]



theorem affine_of_chart {G : Plane Point Line} {B : List Point} (hB : B.Nodup)
    (hn : B.length = 126) (hb : G.Blocks B 7)
    {P : Point} {H : Line} (hp : P ∈ B) (hph : G.incident P H = true)
    (he : G.excess B 7 H ≤ 7) {axis : F → Line} (A : Chart G P H axis)
    (c : Nat → F) (t : F) (r : List F)
    (hlen : r.length + (G.excess B 7 H).toNat = 23)
    (hc : ∀ a, r.count a = (G.excess B 7 (axis a)).toNat)
    (s : F) (hs : s ≠ zF) (hs' : ∀ i, i ≤ 23 → s *F coeff (shifted c t 24) i =
        coeff (prodLin r) (23-i)) : Nonempty (AffineData c t) := by
  classical
  let e := (G.excess B 7 H).toNat
  let pts := (B.filter (fun X => !G.incident X H)).map A.xy
  let p : F → Bool := fun u => decide (A.dir u ∈ B)
  let rs := (elems).filter (fun u => !(p u))
  have hline : (G.ptsOfBOn B H).length = e + 7 := by
    rw [G.ptsOfBOn_length B 7 H]
    have := G.excess_nonneg hb H
    unfold e
    omega
  refine ⟨⟨pts,e,by unfold e; omega,?_,rs,CharTwoField16.elems_nodup.filter _,?_,?_,
    r,hlen,?_,s,hs,hs'⟩⟩
  · unfold pts
    rw [List.length_map]
    have := divided B (fun X => G.incident X H)
    unfold Plane.ptsOfBOn at hline
    omega
  · have hsub : (((elems).filter p).map A.dir) ⊆ G.ptsOfBOn B H := by
      intro X hx
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
      exact (G.mem_ptsOfBOn B H _).mpr
        ⟨of_decide_eq_true (List.mem_filter.mp hu).2, A.horizon u⟩
    have hm := (injNodup (CharTwoField16.elems_nodup.filter p)
      A.distinct).length_le_of_subset hsub
    rw [List.length_map, hline] at hm
    have := divided elems p
    rw [CharTwoField16.elems_len] at this
    unfold rs
    omega
  · intro u hu a
    have hq : A.dir u ∉ B := by simpa [rs,p] using (List.mem_filter.mp hu).2
    obtain ⟨L,hL⟩ := A.parallel u a
    have kk := split_line hB (L := L) (A.dir u) (A.horizon u) A.xy
      (fun z => z.1 +F u *F z.2) a hL
    have := hb L
    rw [kk,ite_eq_right hq,Nat.zero_add] at this
    exact this
  · intro a
    have kk := split_line hB (L := axis a) P hph A.xy Prod.fst a (fun X => A.vertical X a)
    rw [G.ptsOfBOn_length B 7 _, ite_eq_left hp] at kk
    rw [hc]
    have := G.excess_nonneg hb (axis a)
    unfold pts
    omega



def reciprocalRoots (xs : List F) (b : Nat) :=
  List.replicate b zF ++ (xs.filter (fun x => x != zF)).map CharTwoField16.inv

theorem reciprocal_len (xs : List F) (b : Nat) (hl : xs.length + b = 23) :
    (reciprocalRoots xs b).length + xs.count zF = 23 := by
  unfold reciprocalRoots
  rw [List.length_append, List.length_map,List.length_replicate,List.count_eq_length_filter]
  have h := divided xs (fun x => x == zF)
  change b + (xs.filter (fun x => !(x == zF))).length +
      (xs.filter (fun x => x == zF)).length = 23
  omega

theorem factors_one (xs : List F) (b : Nat) (hl : xs.length + b = 23)
    (j : Nat) (hj : j < xs.count oF) :
    coeff (shifted (fun k => coeff (prodLin xs) (23-k)) oF 24) j = zF := by
  have hn : oF ≠ zF := Ne.symm CharTwoField16.zero_ne_one
  have hi := CharTwoField16.mul_inv_cancel _ hn
  rw [one_mulF] at hi
  obtain ⟨a,ha,hc⟩ := prodLin_reciprocal xs b hl
  have hh := reciprocal_len xs b hl
  apply shifted_prodLin_at_one_of_scaled (reciprocalRoots xs b) _ a ha (by omega)
  · intro i h
    have := hc (23-i) (by omega)
    rw [show 23 - (23-i) = i by omega] at this
    exact this
  · unfold reciprocalRoots
    rw [invlist_count,ite_eq_right hn,hi]
    exact hj

theorem affine_of_frame {G : Plane Point Line} {B : List Point} (hB : B.Nodup)
    (hn : B.length = 126) (hb : G.Blocks B 7)
    {P : Point} {I O U : Line} (hp : P ∈ B) (D : Frame F G P I O U)
    (xs : List F) (hl : xs.length + (G.excess B 7 O).toNat = 23)
    (hx : ∀ t, xs.count t = (G.excess B 7 (D.lin t)).toNat)
    (t : F) (he : G.excess B 7 (D.lin t) ≤ 7) :
    Nonempty (AffineData (fun k => coeff (prodLin xs) k) t) := by
  let ys := xs.map (fun x => x +F t)
  let b := (G.excess B 7 O).toNat
  have hy : ys.length + b = 23 := by rwa [show ys.length = xs.length by simp [ys]]
  have hph : G.incident P (D.lin t) = true := by
    apply (G.mem_pencil P _).mp
    apply D.projective.mem_iff.mpr
    exact List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨t,CharTwoField16.elems_mem t,rfl⟩))
  obtain ⟨s,hs,hs'⟩ := prodLin_reciprocal ys b hy
  refine affine_of_chart hB hn hb hp hph he (D.charts t) _ t
    (reciprocalRoots ys b) ?_ ?_ s hs ?_
  · have := reciprocal_len ys b hy
    have hz : ys.count zF = (G.excess B 7 (D.lin t)).toNat := by
      unfold ys
      rw [shift_count,zero_addF,hx]
    rwa [hz] at this
  · intro a
    unfold reciprocalRoots
    rw [invlist_count]
    split
    · rfl
    · unfold ys
      rw [shift_count,hx]
  · intro i hi
    rw [shifted_prodLin xs t (by omega)]
    exact hs' i hi



theorem coordinates_of_frames {S : FinitePlane Point Line} (hf : Coordinatized S F) :
    HasPencilCoordinates S.toPlane F := by
  classical
  intro B hB hn hb P hp I O U hi ho hu hoi hui hou
  let G := S.toPlane
  obtain ⟨D⟩ := hf P I O U hi ho hu hoi hui hou
  let v : F → Nat := fun t => (G.excess B 7 (D.lin t)).toNat
  let xs := copies v elems
  have hx (t : F) : xs.count t = (G.excess B 7 (D.lin t)).toNat := by
    unfold xs
    rw [count_copies v elems CharTwoField16.elems_nodup,ite_eq_left (CharTwoField16.elems_mem t)]
  have hl : xs.length + (G.excess B 7 O).toNat = 23 := by
    have h := G.pencil_sum B hB 7 hn P
    rw [ite_eq_left hp, esum _ D.projective, sum_cons, ← copies_len hb D.lin elems] at h
    change G.excess B 7 O + (xs.length : Int) = 23 at h
    have := G.excess_nonneg hb O
    omega
  let bad : Line → Bool := fun L => decide (G.excess B 7 L > 7)
  let ts := (elems).filter (fun t => !(bad (D.lin t)))
  have ht : ts.length ≥ 14 := by
    have k : ((G.pencil P).filter bad).length ≤ 2 := G.at_most_two_large hB hn hb P
    rw [(D.projective.filter bad).length_eq,List.filter_cons] at k
    have h := divided elems (bad ∘ D.lin)
    rw [CharTwoField16.elems_len] at h
    change ((elems).filter (fun t => !((bad ∘ D.lin) t))).length ≥ 14
    split at k <;> simp only [List.length_cons,List.filter_map,List.length_map] at k <;> omega
  have hz := hx zF
  rw [D.zero] at hz
  have h1 := hx oF
  rw [D.one] at h1
  refine ⟨⟨fun i => coeff (prodLin xs) i, ts,
    CharTwoField16.elems_nodup.filter _,by omega,?_,?_,?_,?_,?_⟩⟩
  · intro t h
    apply affine_of_frame hB hn hb hp D xs hl hx
    simpa [bad] using (List.mem_filter.mp h).2
  · rw [← hz]
    exact prodLin_at_count_zero xs
  · intro i h
    apply prodLin_below_count_zero
    rwa [hz]
  · intro i h _
    apply DegLE_prodLin xs
    unfold G at hl
    omega
  · intro j h
    apply factors_one xs _ hl j
    rwa [h1]

end PlaneBound
