import Projective
import Field16

open Arc146Proof Arc146Incidence PlaneBound
namespace Model16
local infixl:65 " +F " => add16
local infixl:70 " *F " => mul16

/-! Points are represented by (1,x,y), (0,1,x), (0,0,1).
    Lines have coefficients in reverse order, making incidence symmetric. -/
inductive Pt where
  | aff : E → E → Pt
  | inf : E → Pt
  | tip : Pt
  deriving DecidableEq

open Pt
def fieldList := List.finRange 16
def grid (xs : List E) := xs.flatMap (fun x => fieldList.map (aff x))
def projectiveList := grid fieldList ++ (fieldList.map inf ++ [tip])

theorem grid_nodup (xs : List E) (h : xs.Nodup) : (grid xs).Nodup := by
  induction xs with
  | nil => simp [grid]
  | cons x xs ih =>
    obtain ⟨hx,hxs⟩ := List.nodup_cons.mp h
    change (fieldList.map (aff x) ++ grid xs).Nodup
    refine List.nodup_append.mpr ⟨injNodup (List.nodup_finRange _) (by simp),ih hxs,?_⟩
    intro P hp Q hq e
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hp
    obtain ⟨z,hz,hq⟩ := List.mem_flatMap.mp hq
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hq
    exact hx ((aff.inj e).1 ▸ hz)

theorem pnodup : projectiveList.Nodup := by
  refine List.nodup_append.mpr ⟨grid_nodup _ (List.nodup_finRange _), ?_,?_⟩
  · refine List.nodup_append.mpr ⟨injNodup (List.nodup_finRange _) (by simp),by simp,?_⟩
    simp
  · intro P hp Q hq e
    subst Q
    obtain ⟨x,_,hp⟩ := List.mem_flatMap.mp hp
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hp
    simp at hq
theorem pmem (P : Pt) : P ∈ projectiveList := by
  cases P <;> simp [projectiveList,grid,fieldList,List.mem_finRange]
theorem plen : projectiveList.length = 273 := by decide +kernel

/-- b+a*x+y=0, x=b, and the line at infinity. -/
def inc : Pt → Pt → Bool
  | aff x y, aff a b => decide (a *F x +F b = y)
  | aff x _, inf b => decide (x = b)
  | inf x, aff a _ => decide (x = a)
  | inf _, inf _ => false
  | tip, aff _ _ | aff _ _, tip => false
  | _, _ => true

theorem symmetry (P L : Pt) : inc P L = inc L P := by
  cases P <;> cases L <;> simp [inc] <;> try exact eq_comm
  rename_i x y a b
  have hh : ∀ a b x y : E, (a *F x +F b = y) ↔ (x *F a +F y = b) := by
    intro a b x y
    change (CharTwoField16.add (CharTwoField16.mul a x) b = y) ↔
      (CharTwoField16.add (CharTwoField16.mul x a) y = b)
    rw [CharTwoField16.mul_comm a]
    constructor <;> intro h <;> rw [← h, ← CharTwoField16.add_assoc,
      CharTwoField16.add_self,zero_addF]
  exact hh a b x y



def listLine : Pt → E → Pt
  | aff x y, a => aff a (a *F x +F y)
  | inf x, b => aff x b
  | tip, b => inf b

def lastLine : Pt → Pt
  | aff x _ => inf x
  | _ => tip

theorem flip (a x y b : E) : (a *F x +F b = y) ↔ b = a *F x +F y := by
  change (CharTwoField16.add (CharTwoField16.mul a x) b = y) ↔
    b = CharTwoField16.add (CharTwoField16.mul a x) y
  constructor
  · intro h
    rw [← h, ← CharTwoField16.add_assoc,CharTwoField16.add_self,zero_addF]
  · intro h
    rw [h, ← CharTwoField16.add_assoc,CharTwoField16.add_self,zero_addF]

theorem pencil_iff (P L : Pt) :
    inc P L = true ↔ (∃ t, listLine P t = L) ∨ L = lastLine P := by
  cases P <;> cases L <;> simp [inc,listLine,lastLine] <;> try exact eq_comm
  exact (flip _ _ _ _).trans eq_comm

theorem degree17 (P : Pt) : (projectiveList.filter (inc P)).length = 17 := by
  let L := fieldList.map (listLine P) ++ [lastLine P]
  have h : L.Nodup := by
    refine List.nodup_append.mpr ⟨injNodup (List.nodup_finRange _) ?_, by simp, ?_⟩
    · cases P <;> simp [listLine]
    · cases P <;> simp [listLine,lastLine]
  have hm (K : Pt) : K ∈ projectiveList.filter (inc P) ↔ K ∈ L := by
    simp [pmem,pencil_iff,L,fieldList,List.mem_finRange]
  have hl : L.length = 17 := by simp [L,fieldList]
  have h1 := List.Nodup.length_le_of_subset (pnodup.filter (inc P)) (l₂ := L) (fun K hK => (hm K).mp hK)
  have h2 := h.length_le_of_subset (l₂ := projectiveList.filter (inc P))
    (fun K hK => (hm K).mpr hK)
  omega

def Joined (P Q : Pt) := ∃ L, inc P L = true ∧ inc Q L = true ∧
  ∀ K, inc P K = true → inc Q K = true → K = L

theorem Joined.symm {P Q : Pt} (h : Joined P Q) : Joined Q P := by
  obtain ⟨l,h1,h2,hu⟩ := h
  exact ⟨l,h2,h1,fun k h2 h1 => hu k h1 h2⟩

theorem via_pencil (P Q L : Pt) (hp : inc P L = true) (hq : inc Q L = true)
    (h : ∀ t, inc Q (listLine P t) = true → listLine P t = L)
    (h' : inc Q (lastLine P) = true → lastLine P = L) : Joined P Q := by
  refine ⟨L,hp,hq,?_⟩
  intro K hk hl
  rcases (pencil_iff P K).mp hk with ⟨t,rfl⟩|rfl
  · exact h t hl
  · exact h' hl



theorem meets_aff (x y u v a : E) :
    inc (aff u v) (listLine (aff x y) a) = true ↔ a *F (u +F x) = v +F y := by
  simp only [listLine,inc,decide_eq_true_eq]
  let plus := CharTwoField16.add (F := E)
  let times := CharTwoField16.mul (F := E)
  change plus (times a u) (plus (times a x) y) = v ↔ times a (plus u x) = plus v y
  unfold plus times
  rw [← CharTwoField16.add_assoc,CharTwoField16.left_distrib]
  constructor <;> intro h
  · rw [← h,CharTwoField16.add_assoc,CharTwoField16.add_self,CharTwoField16.add_zero]
  · rw [h,CharTwoField16.add_assoc,CharTwoField16.add_self,CharTwoField16.add_zero]

theorem solve (a b : E) (ha : a ≠ 0) : ∃ t, t *F a = b ∧ ∀ s, s *F a = b → s = t := by
  have h : a ≠ CharTwoField16.zero := ha
  refine ⟨CharTwoField16.mul b (CharTwoField16.inv a), ?_,?_⟩
  · change CharTwoField16.mul (CharTwoField16.mul b (CharTwoField16.inv a)) a = b
    rw [CharTwoField16.mul_assoc,inv_mul_cancelF h,CharTwoField16.mul_one]
  · intro s hs
    change CharTwoField16.mul s a = b at hs
    rw [← hs,CharTwoField16.mul_assoc,CharTwoField16.mul_inv_cancel _ h,CharTwoField16.mul_one]

theorem aff_join (x y u v : E) (h : aff x y ≠ aff u v) : Joined (aff x y) (aff u v) := by
  by_cases hx : u = x
  · subst u
    have hv : y ≠ v := fun hv => h (by rw [hv])
    refine via_pencil _ _ (inf x) (by simp [inc]) (by simp [inc]) ?_ (fun _ => rfl)
    intro a ha
    rw [meets_aff] at ha
    change CharTwoField16.mul a (CharTwoField16.add x x) = CharTwoField16.add v y at ha
    rw [CharTwoField16.add_self,CharTwoField16.mul_zero] at ha
    exact (hv (add_eq_zero_iffF.mp ha.symm).symm).elim
  have hh : u +F x ≠ 0 := fun he => hx (add_eq_zero_iffF.mp he)
  obtain ⟨a,ha,hu⟩ := solve _ (v +F y) hh
  refine via_pencil _ _ (listLine (aff x y) a)
    ((pencil_iff _ _).mpr (.inl ⟨a,rfl⟩)) ((meets_aff _ _ _ _ _).mpr ha) ?_ ?_
  · intro t ht
    rw [hu t ((meets_aff _ _ _ _ _).mp ht)]
  · simp [lastLine,inc,hx]



theorem aff_inf (x y z : E) : Joined (aff x y) (inf z) := by
  refine via_pencil _ _ (listLine (aff x y) z)
    ((pencil_iff _ _).mpr (.inl ⟨z,rfl⟩)) (by simp [inc,listLine]) ?_ ?_
  · intro t ht
    simp [inc,listLine] at ht
    rw [ht]
  · simp [lastLine,inc]

theorem aff_tip (x y : E) : Joined (aff x y) tip := by
  exact via_pencil _ _ (inf x) (by simp [inc]) (by simp [inc])
    (by simp [inc,listLine]) (fun _ => rfl)

theorem inf_tip (x : E) : Joined (inf x) tip := by
  exact via_pencil _ _ tip (by simp [inc]) (by simp [inc])
    (by simp [inc,listLine]) (fun _ => rfl)

theorem join (P Q : Pt) (h : P ≠ Q) : Joined P Q := by
  cases P <;> cases Q
  · exact aff_join _ _ _ _ h
  · exact aff_inf _ _ _
  · exact aff_tip _ _
  · exact (aff_inf _ _ _).symm
  · rename_i x y
    have hh : y ≠ x := fun hy => h (by rw [hy])
    exact via_pencil _ _ tip (by simp [inc]) (by simp [inc])
      (by simp [inc,listLine,hh]) (fun _ => rfl)
  · exact inf_tip _
  · exact (aff_tip _ _).symm
  · exact (inf_tip _).symm
  · exact (h rfl).elim

noncomputable def meet (L K : Pt) : Pt :=
  if h : L = K then tip else Classical.choose (join L K h)

noncomputable def PG : FinitePlane Pt Pt where
  allLines := projectiveList
  allLines_nodup := pnodup
  allLines_len := plen
  complete := pmem
  incident := inc
  pencilSize := degree17
  join := join
  meetPt := meet
  meet_left := by
    intro L K h
    rw [symmetry,meet,dite_eq_right h]
    exact (Classical.choose_spec (join L K h)).1
  meet_right := by
    intro L K h
    rw [symmetry,meet,dite_eq_right h]
    exact (Classical.choose_spec (join L K h)).2.1
  points := projectiveList
  nodup := pnodup
  completePts := pmem
  cardinal := plen
  lineSize := by
    intro L
    rw [show (fun P => inc P L) = inc L from funext (fun P => symmetry P L)]
    exact degree17 L
end Model16

