import Star4.Witness
import Star4.BoundarySecants
open Set
noncomputable section
namespace Star4
set_option maxHeartbeats 1600000
namespace Sym

def act (m : Sym) (x : V3) : V3 :=
  ⟨m.a*x.x+m.r*x.y+m.q*x.z,m.r*x.x+m.b*x.y+m.p*x.z,m.q*x.x+m.p*x.y+m.c*x.z⟩

def Barrier (m : Sym) (g : V3) : Prop :=
  ∀ z : Plane, (m.shift z).PSD → (m.shift z).det=0 → 0 < m.coeff g z

theorem pd_adj {m : Sym} (h : m.PD) : m.adj.PD := by
  have hb : 0 < m.b := by simpa [form] using h ⟨0,1,0⟩ (Or.inr (Or.inl one_ne_zero))
  have hc : 0 < m.c := by simpa [form] using h ⟨0,0,1⟩ (Or.inr (Or.inr one_ne_zero))
  have hd := h.leading.2.2
  refine sylvester ?_ ?_ ?_
  · have hv := h ⟨0,-m.p,m.b⟩ (Or.inr (Or.inr hb.ne'))
    apply pos_of_mul_pos_right _ hb.le
    simp only [form,adj] at hv ⊢
    linarith only [hv]
  · have he : m.adj.minor=m.c*m.det := by simp only [adj,minor,det]; ring
    rw [he]; exact mul_pos hc hd
  · have he : m.adj.det=m.det^2 := by simp only [adj,det]; ring
    rw [he]; exact sq_pos_of_pos hd

lemma minor_row (m : Sym) : m.adj.b*m.adj.c-m.adj.p^2=m.a*m.det := by
  simp only [adj,det]; ring

theorem row_identity (m : Sym) (g : V3) :
    m.adj.b*m.adj.form g-(m.adj.act g).y^2 =
    m.det*(m.c*g.x^2-2*m.q*g.x*g.z+m.a*g.z^2) := by
  simp only [adj,act,det,form]; ring

lemma singular_row {m : Sym} {g : V3} (hm : m.PSD) (hz : m.det=0)
    (hc : 0 < m.adj.p) (hg : 0 < m.adj.form g) : (m.adj.act g).y ≠ 0 := by
  have hp : m.adj.PSD := adj_zero_det hm hz
  have hh := m.minor_row
  rw [hz,mul_zero] at hh
  have hb : 0 < m.adj.b := by
    refine lt_of_le_of_ne hp.diag.2.1 ?_
    intro hn
    rw [← hn,zero_mul] at hh
    linarith only [hh,sq_pos_of_pos hc]
  apply GeometryAudit.row_nonzero _ hb hg
  have e := row_identity m g
  rw [hz,zero_mul] at e
  exact (sub_eq_zero.mp e).symm

end Sym
theorem Witness.barrier {B R : Table} {z : Plane} {a : ℝ} (h : Witness B R z a) :
    (Minus B z).Barrier (gCol B) := by
  intro x hx he
  have hf : x ∈ frontier (Minus B z).region := by
    refine ⟨subset_closure hx,fun hi => ?_⟩
    exact (Sym.strict_of_interior h.order.right hi).leading.2.2.ne' he
  rw [← h.order.same] at hf
  have hh := h.boundary hf
  exact lt_of_le_of_lt hh.1 hh.2

/-- These parameters refer to one ordered coordinate triple. -/
structure Spec (m : Sym) (a b c : ℝ) : Prop where
  ha : 0 < a
  hb : 0 < b
  hc : 0 < c
  small : a+b+c<1
  trace : m.a+m.b+m.c=1+a^2+b^2+c^2
  off1 : m.p=b*c-a
  off2 : m.q=a*c-b
  off3 : m.r=a*b-c

namespace Spec
variable {m : Sym} {a b c : ℝ}
theorem shift (h : Spec m a b c) (x : Plane) : Spec (m.shift x) a b c :=
  ⟨h.ha,h.hb,h.hc,h.small,by simp only [Sym.shift]; linarith only [h.trace],
    h.off1,h.off2,h.off3⟩

theorem ids (h : Spec m a b c) :
    m.adj.p=a*(m.a-b^2-c^2)+b*c*(1+a^2-m.a) ∧
    m.adj.b+m.adj.c-2*m.adj.p=(m.a-(b+c)^2)*((1-a)^2-m.a) ∧
    m.adj.b+m.adj.c+2*m.adj.p=(m.a-(b-c)^2)*((1+a)^2-m.a) := by
  have ht := congrArg (fun s : ℝ => m.a*s) h.trace
  dsimp only at ht
  simp only [Sym.adj,h.off1,h.off2,h.off3]
  refine ⟨by ring,?_,?_⟩ <;> linarith only [ht]

theorem interval (h : Spec m a b c) : (b+c)^2 < (1-a)^2 := by
  have hv : 0 < (1-a)-(b+c) := by linarith only [h.small]
  have hw : 0 < (1-a)+(b+c) := by linarith only [hv,h.hb,h.hc]
  linarith only [mul_pos hv hw]

theorem cofactor (h : Spec m a b c) (hp : m.adj.PSD) : 0 < m.adj.p := by
  have he := hp ⟨0,1,-1⟩
  simp only [Sym.form] at he
  have hl : 0 ≤ (m.a-(b+c)^2)*((1-a)^2-m.a) := by linarith only [h.ids.2.1,he]
  have lo : (b+c)^2 ≤ m.a := by
    by_contra! hn
    exact (not_lt.mpr hl) (mul_neg_of_neg_of_pos (sub_neg.mpr hn) (sub_pos.mpr (hn.trans h.interval)))
  have hi : m.a ≤ (1-a)^2 := by
    by_contra! hn
    exact (not_lt.mpr hl) (mul_neg_of_pos_of_neg (sub_pos.mpr (h.interval.trans hn)) (sub_neg.mpr hn))
  rw [h.ids.1]
  have l : 0 < m.a-b^2-c^2 := by linarith only [lo,mul_pos h.hb h.hc]
  have u : 0 < 1+a^2-m.a := by linarith only [hi,h.ha]
  exact add_pos (mul_pos h.ha l) (mul_pos (mul_pos h.hb h.hc) u)

theorem bounds (h : Spec m a b c) (hp : m.PD) : (b+c)^2 < m.a ∧ m.a < (1-a)^2 := by
  have he := Sym.pd_adj hp ⟨0,1,-1⟩ (Or.inr (Or.inl one_ne_zero))
  simp only [Sym.form] at he
  have hl : 0 < (m.a-(b+c)^2)*((1-a)^2-m.a) := by linarith only [h.ids.2.1,he]
  rcases (mul_pos_iff.mp hl) with hh|hh
  · exact ⟨sub_pos.mp hh.1,sub_pos.mp hh.2⟩
  · exfalso; linarith only [hh.1,hh.2,h.interval]

#print axioms cofactor
#print axioms bounds
end Spec
end Star4
