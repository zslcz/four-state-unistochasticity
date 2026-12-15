import Star4.Secant
noncomputable section
namespace Star4
set_option maxHeartbeats 1000000
def V3.cyc (v : V3) := V3.mk v.y v.z v.x
def Sym.cyc (m : Sym) := Sym.mk m.b m.c m.a m.q m.r m.p
namespace Sym
variable {m : Sym} {g v : V3}
theorem cyc_det (m : Sym) : m.cyc.det=m.det := by simp only [det,cyc]; ring
theorem cyc_form (m : Sym) (v : V3) : m.cyc.form v.cyc=m.form v := by
  simp only [cyc,V3.cyc,form]; ring
theorem cyc_act (m : Sym) (v : V3) : m.cyc.act v.cyc=(m.act v).cyc := by
  simp only [cyc,V3.cyc,act]
  congr 1 <;> ring
theorem cyc_adj (m : Sym) : m.cyc.adj=m.adj.cyc := by
  simp only [cyc,adj]
  congr 1 <;> ring
theorem cyc_pd (hp : m.PD) : m.cyc.PD := by
  intro v hv
  have he : v.cyc.cyc.nz := by
    rcases hv with h|h|h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact Or.inl h
  exact (cyc_form m v.cyc.cyc).symm ▸ hp _ he

theorem cyc_barrier (hb : m.Barrier g) : m.cyc.Barrier g.cyc := by
  intro z hm he
  let w := (-z.1-z.2,z.1)
  have hs : m.cyc.shift z=(m.shift w).cyc := by
    simp only [w,cyc,shift]
    congr 1 <;> ring
  rw [hs,cyc_det] at he
  rw [hs] at hm
  have ht : (m.shift w).PSD := by
    intro x
    rw [← cyc_form]; exact hm _
  unfold coeff
  rw [hs,cyc_adj,cyc_form]
  exact hb _ ht he

theorem kernel (hp : m.PD) (v : V3) : ∃ x : V3, m.act x=v := by
  let t := m.adj.act v
  have hn := hp.leading.2.2.ne'
  refine ⟨⟨t.x/m.det,t.y/m.det,t.z/m.det⟩,?_⟩
  conv_rhs => rw [show v=V3.mk v.x v.y v.z from rfl]
  simp only [act]
  congr 1 <;> field_simp [hn] <;> simp only [t,act,adj,det] <;> ring

end Sym

theorem Spec.cyc {a b c : ℝ} {m : Sym} (h : Spec m a b c) :
    Spec m.cyc b c a := by
  refine ⟨h.hb,h.hc,h.ha,by linarith only [h.small],?_,?_,?_,?_⟩
  all_goals simp only [Sym.cyc]
  all_goals linarith only [h.trace,h.off1,h.off2,h.off3]

structure ThreeGaps (m : Sym) (d v : V3) : Prop where
  x : Gap d.x d.y d.z m.a v.y v.z
  y : Gap d.y d.z d.x m.b v.z v.x
  z : Gap d.z d.x d.y m.c v.x v.y

theorem three_secants {m : Sym} {d g v : V3}
    (hs : Spec m d.x d.y d.z) (hp : m.PD) (hb : m.Barrier g) (he : m.act v=g) :
    ThreeGaps m d v := by
  have hv := (m.cyc_act v).trans (congrArg V3.cyc he)
  have hw := (m.cyc.cyc_act v.cyc).trans (congrArg V3.cyc hv)
  exact ⟨Sym.secant hs hp hb he,Sym.secant hs.cyc (Sym.cyc_pd hp) (Sym.cyc_barrier hb) hv,
    Sym.secant hs.cyc.cyc (Sym.cyc_pd (Sym.cyc_pd hp))
      (Sym.cyc_barrier (Sym.cyc_barrier hb)) hw⟩

#print axioms Sym.kernel
#print axioms three_secants
end Star4
