import Concrete
open Arc146Proof Arc146Incidence PlaneBound
namespace Model16
open Pt
local infixl:65 " +F " => CharTwoField16.add
local infixl:70 " *F " => CharTwoField16.mul
local notation "zF" => (CharTwoField16.zero : E)
local notation "oF" => (CharTwoField16.one : E)

def form (a b c : E) : Pt → E
  | aff x y => (a *F x +F c) +F b *F y
  | inf x => a +F b *F x
  | tip => b

theorem swap_add (a b c d : E) : (a +F b) +F (c +F d) = (a +F c) +F (b +F d) := by
  rw [CharTwoField16.add_assoc, add_left_commF b c,← CharTwoField16.add_assoc]

theorem distrib (a b c : E) : (a +F b) *F c = a *F c +F b *F c := by
  rw [CharTwoField16.mul_comm,CharTwoField16.left_distrib,CharTwoField16.mul_comm c a,
    CharTwoField16.mul_comm c b]

theorem form_add (a b c x y z : E) :
    form (a +F x) (b +F y) (c +F z) = fun p => form a b c p +F form x y z p := by
  funext p
  cases p with
  | aff u v =>
    simp only [form,distrib]
    rw [swap_add (a *F u) (x *F u),swap_add (a *F u +F c) (x *F u +F z)]
  | inf u => simp only [form,distrib]; rw [swap_add]
  | tip => rfl

theorem form_scale (k a b c : E) :
    form (k *F a) (k *F b) (k *F c) = fun p => k *F form a b c p := by
  funext p
  cases p <;> simp only [form,CharTwoField16.left_distrib,CharTwoField16.mul_assoc]

theorem aff_equation (a c : E) (P : Pt) :
    inc P (aff a c) = true ↔ form a oF c P = zF := by
  cases P with
  | aff x y =>
    simp only [inc,decide_eq_true_eq,form,one_mulF,add_eq_zero_iffF]
    rfl
  | inf x =>
    simp only [inc,decide_eq_true_eq,form,one_mulF,add_eq_zero_iffF]
    exact eq_comm
  | tip =>
    simp [inc,form,Ne.symm (CharTwoField16.zero_ne_one (F := E))]

theorem inf_equation (c : E) (P : Pt) :
    inc P (inf c) = true ↔ form oF zF c P = zF := by
  cases P <;> simp [inc,form,one_mulF,zero_mulF,CharTwoField16.add_zero,add_eq_zero_iffF,
    Ne.symm (CharTwoField16.zero_ne_one (F := E))]

theorem tip_equation (P : Pt) : inc P tip = true ↔ form zF zF oF P = zF := by
  cases P <;> simp [inc,form,zero_mulF,CharTwoField16.add_zero,zero_addF,
    Ne.symm (CharTwoField16.zero_ne_one (F := E))]



theorem scale_zero (k a b c : E) (hk : k ≠ zF) (P : Pt) :
    form (CharTwoField16.inv k *F a) (CharTwoField16.inv k *F b)
      (CharTwoField16.inv k *F c) P = zF ↔ form a b c P = zF := by
  rw [form_scale]
  constructor
  · intro h
    have hh := congrArg (CharTwoField16.mul k) h
    rw [← CharTwoField16.mul_assoc,CharTwoField16.mul_inv_cancel _ hk,
        one_mulF,CharTwoField16.mul_zero] at hh
    exact hh
  · intro h
    simp only [h, CharTwoField16.mul_zero]

def represented : LinearSystem E PG.toPlane where
  word := fun f => ∃ a b c, f = form a b c
  add := by
    rintro _ _ ⟨a,b,c,rfl⟩ ⟨x,y,z,rfl⟩
    exact ⟨_,_,_,(form_add a b c x y z).symm⟩
  scale := by
    rintro k _ ⟨a,b,c,rfl⟩
    exact ⟨_,_,_,(form_scale k a b c).symm⟩
  equations := by
    intro L
    cases L with
    | aff a c => exact ⟨_,⟨a,oF,c,rfl⟩,aff_equation a c⟩
    | inf c => exact ⟨_,⟨oF,zF,c,rfl⟩,inf_equation c⟩
    | tip => exact ⟨_,⟨zF,zF,oF,rfl⟩,tip_equation⟩
  lines := by
    rintro _ ⟨a,b,c,rfl⟩ ⟨P,hP⟩
    by_cases hb : b = zF
    · subst b
      by_cases ha : a = zF
      · subst a
        have hc : c ≠ zF := by
          intro h
          subst c
          apply hP
          cases P <;> simp [form,zero_mulF,zero_addF]
        refine ⟨tip,?_⟩
        intro p
        have h := scale_zero c zF zF c hc p
        rw [CharTwoField16.mul_zero,inv_mul_cancelF hc] at h
        exact (tip_equation p).trans h
      · refine ⟨inf (CharTwoField16.inv a *F c),?_⟩
        intro p
        have h := scale_zero a a zF c ha p
        rw [CharTwoField16.mul_zero,inv_mul_cancelF ha] at h
        exact (inf_equation _ p).trans h
    · refine ⟨aff (CharTwoField16.inv b *F a) (CharTwoField16.inv b *F c),?_⟩
      intro p
      have h := scale_zero b a b c hb p
      rw [inv_mul_cancelF hb] at h
      exact (aff_equation _ _ p).trans h

theorem upper146 (A : List Pt) (hA : A.Nodup)
    (harc : ∀ L, (A.filter (fun p => inc p L)).length ≤ 10) :
    A.length ≤ 146 :=
  arc_length_le_146_of_linear_system PG represented A hA harc

#print axioms upper146
end Model16
