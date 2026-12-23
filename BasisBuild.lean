import LinearSystem

/-!
A projective basis adapted to three ordered lines of a pencil.
The construction is independent of every proposed blocking set.
-/

open Arc146Proof Arc146Incidence
namespace PlaneBound

variable {F Point Line : Type} [CharTwoField16 F]
local infixl:65 " +F " => CharTwoField16.add
local infixl:70 " *F " => CharTwoField16.mul
local notation "zF" => (CharTwoField16.zero : F)

private theorem other_entry {α : Type} (xs : List α) (h : xs.Nodup)
    (hlen : xs.length = 17) (P : α) : ∃ Q ∈ xs, P ≠ Q := by
  cases xs with
  | nil => simp at hlen
  | cons A xs =>
    cases xs with
    | nil => simp at hlen
    | cons B xs =>
      by_cases hp : P = A
      · refine ⟨B, by simp, ?_⟩
        intro hpb
        have hab : A = B := hp.symm.trans hpb
        exact (List.nodup_cons.mp h).1 (by simp [hab])
      · exact ⟨A, by simp, hp⟩

private theorem other_on (S : FinitePlane Point Line) (P : Point) (L : Line) :
    ∃ Q, S.incident Q L = true ∧ P ≠ Q := by
  obtain ⟨Q,hq,hn⟩ := other_entry _ (S.nodup.filter (fun X => S.incident X L))
    (S.lineSize L) P
  exact ⟨Q, (List.mem_filter.mp hq).2, hn⟩

private theorem line_missing (S : FinitePlane Point Line) (P : Point) :
    ∃ L, S.incident P L ≠ true := by
  apply Classical.byContradiction
  intro h
  have hall : ∀ L ∈ S.allLines, S.incident P L = true := by
    intro L _
    exact Classical.byContradiction (fun hL => h ⟨L,hL⟩)
  have he : S.allLines.filter (S.incident P) = S.allLines :=
    List.filter_eq_self.mpr hall
  have hp := S.pencilSize P
  rw [he, S.allLines_len] at hp
  omega

private theorem same_join (G : Plane Point Line) {P Q : Point} {L K : Line}
    (hne : P ≠ Q) (hpl : G.incident P L = true) (hql : G.incident Q L = true)
    (hpk : G.incident P K = true) (hqk : G.incident Q K = true) : L = K := by
  obtain ⟨_,_,_,uniq⟩ := G.join P Q hne
  exact (uniq L hpl hql).trans (uniq K hpk hqk).symm

/-- Pick equations for O, I and a line missing P. Normalize the equation
    of I against that of O on U away from P. Their sum then cuts out U. -/
theorem exists_basis (S : FinitePlane Point Line) (W : LinearSystem F S.toPlane)
    (P : Point) (I O U : Line)
    (hi : S.incident P I = true) (ho : S.incident P O = true)
    (hu : S.incident P U = true)
    (hoi : O ≠ I) (hui : U ≠ I) (hou : O ≠ U) :
    Nonempty (Basis S.toPlane W P I O U) := by
  obtain ⟨Q,hqu,hpq⟩ := other_on S P U
  obtain ⟨R,hro,hpr⟩ := other_on S P O
  obtain ⟨L,hpl⟩ := line_missing S P
  obtain ⟨X,hx,vert⟩ := W.equations O
  obtain ⟨Y₀,hy₀,hor₀⟩ := W.equations I
  obtain ⟨Z,hz,hl⟩ := W.equations L
  have px : X P = zF := (vert P).mp ho
  have pz : Z P ≠ zF := fun he => hpl ((hl P).mpr he)
  have xq : X Q ≠ zF := by
    intro he
    exact hou (same_join S.toPlane hpq ho ((vert Q).mpr he) hu hqu)
  have yq : Y₀ Q ≠ zF := by
    intro he
    exact hui (same_join S.toPlane hpq hu hqu hi ((hor₀ Q).mpr he))
  let k := X Q *F CharTwoField16.inv (Y₀ Q)
  have hk : k *F Y₀ Q = X Q := by
    unfold k
    rw [CharTwoField16.mul_assoc, inv_mul_cancelF yq, CharTwoField16.mul_one]
  have kn : k ≠ zF := by
    intro he
    rw [he, zero_mulF] at hk
    exact xq hk.symm
  let Y := fun T => k *F Y₀ T
  have hy : W.word Y := W.scale k Y₀ hy₀
  have hor : ∀ T, S.incident T I = true ↔ Y T = zF := by
    intro T
    rw [hor₀]
    constructor
    · intro he
      change k *F Y₀ T = zF
      rw [he, CharTwoField16.mul_zero]
    · intro he
      exact (mul_eq_zeroF (a := k) (b := Y₀ T) he).resolve_left kn
  have py : Y P = zF := (hor P).mp hi
  have origin : ∀ T, X T = zF → Y T = zF → T = P := by
    intro T hxt hyt
    exact Classical.byContradiction fun ht => hoi
      (same_join S.toPlane (Ne.symm ht) ho ((vert T).mpr hxt) hi ((hor T).mpr hyt))
  have xr : X R = zF := (vert R).mp hro
  have yr : Y R ≠ zF := fun he => hpr (origin R xr he).symm
  have hsum : ∃ T, Y T +F X T ≠ zF := by
    refine ⟨R, ?_⟩
    rw [xr, CharTwoField16.add_zero]
    exact yr
  obtain ⟨K,hd⟩ := W.lines (fun T => Y T +F X T) (W.add Y X hy hx) hsum
  have hpk : S.incident P K = true := (hd P).mpr (by rw [px,py,zero_addF])
  have hqk : S.incident Q K = true := (hd Q).mpr (add_eq_zero_iffF.mpr hk)
  have hku : K = U := same_join S.toPlane hpq hpk hqk hu hqu
  subst K
  exact ⟨⟨X,Y,Z,hx,hy,hz,px,py,pz,origin,hor,vert,hd,⟨R,xr,yr⟩⟩⟩

end PlaneBound
