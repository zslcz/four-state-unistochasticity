import Star4.Separation
import Star4.Basic
open Set
noncomputable section
namespace Star4
set_option maxHeartbeats 1700000

abbrev Row := I → ℝ
def mass (B : Table) : Row := fun i => B i 0 + B i 1
def diff (B : Table) (a b : I) : Row := fun i => B i a - B i b
def lift3 (x : Row) : V3 := ⟨x 0+x 1,x 0+x 2,x 0+x 3⟩
def weights (w : Row) : V3 := ⟨w 0+w 1-1,w 0+w 2-1,w 0+w 3-1⟩
def neg3 (v : V3) : V3 := ⟨-v.x,-v.y,-v.z⟩

def dCol (B : Table) := weights (mass B)
def fCol (B : Table) := lift3 (diff B 0 1)
def gCol (B : Table) := lift3 (diff B 2 3)

/-- The first two shape coordinates are free; the third is 1-x-y. -/
def pencil (d : V3) (z : Plane) : Sym :=
  ⟨z.1+d.x^2,z.2+d.y^2,1-z.1-z.2+d.z^2,
   d.y*d.z+d.x,d.x*d.z+d.y,d.x*d.y+d.z⟩
def Plus (B : Table) (z : Plane) := pencil (dCol B) z
def Minus (B : Table) (z : Plane) := pencil (neg3 (dCol B)) z
def Fits (B : Table) (u : ℝ) (z : Plane) : Prop :=
  Sym.joint (Plus B z) (Minus B z) (fCol B) (gCol B) u 0

theorem pencil_shift (d : V3) (z w : Plane) : (pencil d z).shift w=pencil d (z+w) := by
  simp only [pencil,Sym.shift,Prod.fst_add,Prod.snd_add]
  congr 1 <;> ring

theorem common_det (B : Table) (z : Plane) : (Plus B z).common (Minus B z) := by
  intro w
  unfold Plus Minus
  rw [pencil_shift,pencil_shift]
  simp only [Sym.det,pencil,neg3]
  ring

theorem recenter (B : Table) (u : ℝ) (z w : Plane) :
    Sym.joint (Plus B z) (Minus B z) (fCol B) (gCol B) u w ↔ Fits B u (z+w) := by
  simp only [Fits,Sym.joint,mem_inter_iff,Sym.region,mem_setOf_eq,Sym.shift_zero]
  unfold Plus Minus
  simp only [Sym.commute,pencil_shift]

def gram (p q l : V3) : Sym :=
  ⟨p.x^2+q.x^2+l.x^2,p.y^2+q.y^2+l.y^2,p.z^2+q.z^2+l.z^2,
   p.y*p.z+q.y*q.z+l.y*l.z,p.x*p.z+q.x*q.z+l.x*l.z,p.x*p.y+q.x*q.y+l.x*l.y⟩

theorem gram_block (p q l : V3) :
    ((gram p q l).block l 1).PSD ∧ ((gram p q l).block l 1).det=0 := by
  constructor
  · intro x
    have he : ((gram p q l).block l 1).form x = (p.dot x)^2+(q.dot x)^2 := by
      rw [Sym.block_form]
      simp only [gram,Sym.form,V3.dot]
      ring
    rw [he]
    exact add_nonneg (sq_nonneg _) (sq_nonneg _)
  · simp only [Sym.det,Sym.block,Sym.update,gram,one_pow,neg_mul,one_mul,← sub_eq_add_neg]
    ring

def shapeOf (p q l d : V3) : Plane :=
  ((gram p q l).a-d.x^2,(gram p q l).b-d.y^2)

def Closed (p : Row) := p 0+p 1+p 2+p 3=0
structure Frame (p q l w : Row) : Prop where
  hp : Closed p
  hq : Closed q
  hl : Closed l
  hw : w 0+w 1+w 2+w 3=2
  lengths : ∀ i, (p i)^2+(q i)^2+(l i)^2=(w i)^2

/-- All four norm equations are used. No division by any mass. -/
theorem shape_frame {p q l w : Row} (h : Frame p q l w) :
    pencil (weights w) (shapeOf (lift3 p) (lift3 q) (lift3 l) (weights w)) =
      gram (lift3 p) (lift3 q) (lift3 l) := by
  have hp : p 3 = -(p 0+p 1+p 2) := by have e := h.hp; unfold Closed at e; linarith only [e]
  have hq : q 3 = -(q 0+q 1+q 2) := by have e := h.hq; unfold Closed at e; linarith only [e]
  have hl : l 3 = -(l 0+l 1+l 2) := by have e := h.hl; unfold Closed at e; linarith only [e]
  have hw : w 3 = 2-(w 0+w 1+w 2) := by linarith only [h.hw]
  have e := h.lengths 3
  rw [hp,hq,hl,hw] at e
  simp only [pencil,shapeOf,lift3,gram,weights,hp,hq,hl,hw]
  congr 1 <;> linarith only [h.lengths 0,h.lengths 1,h.lengths 2,e]

#print axioms common_det
#print axioms shape_frame
#print axioms gram_block
end Star4
