import Star4.Orient
open Set
noncomputable section
namespace Star4
set_option maxHeartbeats 2500000
namespace Sym
variable {m : Sym} {f r : V3}
def sub (m : Sym) (f : V3) := m.block f 1
structure Kernel (m : Sym) (f r : V3) : Prop where
  pd : m.PD
  act : m.act r=f
  norm : m.form r=1

lemma form_act (m : Sym) (r : V3) : r.dot (m.act r)=m.form r := by
  simp only [V3.dot,act,form]; ring
lemma identity (m : Sym) (r : V3) : m.adj.form (m.act r) = m.det*m.form r := by
  simp only [adj,act,form,det]; ring
lemma of_zero (hm : m.PD) (hv : m.act r=f) (hd : (m.sub f).det=0) : Kernel m f r := by
  subst f
  rw [sub,det_block,one_pow,one_mul,identity] at hd
  refine ⟨hm,rfl,mul_left_cancel₀ hm.leading.2.2.ne' ?_⟩
  linarith only [hd]

theorem recover_psd (hm : m.PD) (hd : (m.sub f).det=0) : (m.sub f).PSD := by
  obtain ⟨v,hv⟩ := kernel hm f
  have he := (of_zero hm hv hd).norm
  subst f
  intro x
  let t := (m.act v).dot x
  let w := V3.mk (x.x-t*v.x) (x.y-t*v.y) (x.z-t*v.z)
  have hid : m.form w=m.form x-2*t*((m.act v).dot x)+t^2*m.form v := by
    simp only [w,form,act,V3.dot]; ring
  have hi := hm.psd w
  rw [hid,he] at hi
  rw [sub,block_form,one_pow,one_mul]
  change 0 ≤ m.form x-t^2
  change 0 ≤ m.form x-2*t*t+t^2*1 at hi
  linarith only [hi]

def dyad (p : V3) (D : ℝ) : Sym :=
  ⟨D*p.x^2,D*p.y^2,D*p.z^2,D*p.y*p.z,D*p.x*p.z,D*p.x*p.y⟩

theorem Kernel.adj_eq (h : Kernel m f r) : (m.sub f).adj=dyad r m.det := by
  have he := h.norm
  rw [← h.act]
  let y := (m.sub (m.act r)).adj
  have ht : y = Sym.mk
      ((1-m.form r)*m.adj.a+(dyad r m.det).a)
      ((1-m.form r)*m.adj.b+(dyad r m.det).b)
      ((1-m.form r)*m.adj.c+(dyad r m.det).c)
      ((1-m.form r)*m.adj.p+(dyad r m.det).p)
      ((1-m.form r)*m.adj.q+(dyad r m.det).q)
      ((1-m.form r)*m.adj.r+(dyad r m.det).r) := by
    simp only [y,sub,block,update,Sym.act,adj,dyad,det,form]
    congr 1 <;> ring
  change y=_
  rw [ht,he]
  simp

def lin (v : V3) (n : Plane) : ℝ := v.x^2*n.1+v.y^2*n.2-v.z^2*(n.1+n.2)
def quad (m : Sym) (n : Plane) : ℝ :=
  -m.a*n.2*(n.1+n.2)-m.b*n.1*(n.1+n.2)+m.c*n.1*n.2
def cub (n : Plane) : ℝ := -n.1*n.2*(n.1+n.2)

lemma Kernel.shape (h : Kernel m f r) (x : Plane) (t : ℝ) :
    ((m.sub f).shift (t • x)).det =
    t*(m.det*lin r x+t*(quad (m.sub f) x + t*cub x)) := by
  let X := m.sub f
  have he : (X.shift (t • x)).det =
      X.det + t*(X.adj.a*x.1+X.adj.b*x.2-X.adj.c*(x.1+x.2)+t*(quad X x+t*cub x)) := by
    simp only [det,adj,shift,quad,cub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]; ring
  have hd : X.det=0 := by
    dsimp only [X,sub]
    rw [det_block,← h.act,identity,h.norm]; ring
  have hh : X.adj=dyad r m.det := h.adj_eq
  rw [hd,hh] at he
  rw [he]
  simp only [dyad,lin,X]
  ring
end Sym

namespace Oriented
variable {B R : Table} {z : Plane} {a : ℝ}
theorem kernels (h : Oriented B R z a) :
    ∃ r v, Sym.Kernel (Plus B z) (fCol B) r ∧ Sym.Kernel (Minus B z) (gCol B) v := by
  obtain ⟨r,hr⟩ := Sym.kernel h.witness.order.left (fCol B)
  obtain ⟨v,hv⟩ := Sym.kernel h.witness.order.right (gCol B)
  have hz := h.witness.fits
  simp only [Fits,Sym.joint,Sym.shift_zero] at hz
  exact ⟨r,v,Sym.of_zero h.witness.order.left hr hz.2.1,Sym.of_zero h.witness.order.right hv hz.2.2⟩
end Oriented
#print axioms Sym.Kernel.adj_eq
#print axioms Sym.Kernel.shape
end Star4
