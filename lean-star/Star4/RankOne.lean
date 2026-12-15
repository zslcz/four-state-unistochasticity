import Star4.PSD

noncomputable section
namespace Star4.Sym
set_option maxHeartbeats 1700000

def update (m : Sym) (v : V3) (s : ℝ) : Sym :=
  ⟨m.a+s*v.x^2,m.b+s*v.y^2,m.c+s*v.z^2,
    m.p+s*v.y*v.z,m.q+s*v.x*v.z,m.r+s*v.x*v.y⟩
def adj (m : Sym) : Sym :=
  ⟨m.b*m.c-m.p^2,m.a*m.c-m.q^2,m.a*m.b-m.r^2,
   m.r*m.q-m.a*m.p,m.r*m.p-m.b*m.q,m.q*m.p-m.c*m.r⟩
def block (m : Sym) (v : V3) (u : ℝ) := m.update v (-(u^2))

theorem update_form (m : Sym) (v x : V3) (s : ℝ) :
    (m.update v s).form x=m.form x+s*(v.dot x)^2 := by
  simp only [form,update,V3.dot]; ring

theorem det_update (m : Sym) (v : V3) (s : ℝ) :
    (m.update v s).det=m.det+s*m.adj.form v := by
  simp only [det,adj,update,form]
  ring

theorem det_block (m : Sym) (v : V3) (u : ℝ) :
    (m.block v u).det=m.det-u^2*m.adj.form v := by
  rw [block,det_update,neg_mul,sub_eq_add_neg]

theorem block_form (m : Sym) (v x : V3) (u : ℝ) :
    (m.block v u).form x=m.form x-u^2*(v.dot x)^2 := by
  rw [block,update_form,neg_mul,sub_eq_add_neg]

theorem adj_zero_det {m : Sym} (hm : m.PSD) (hz : m.det=0) (v : V3) :
    0 ≤ m.adj.form v := by
  have h : (m.update v 1).PSD := by
    intro x
    rw [update_form,one_mul]
    exact add_nonneg (hm x) (sq_nonneg _)
  simpa only [det_update,hz,one_mul,zero_add] using h.det_nn

theorem block_pd {m : Sym} {v : V3} {u : ℝ} (hm : m.PD)
    (hb : (m.block v 1).PSD) (hu : u ∈ Set.Ioo (0:ℝ) 1) : (m.block v u).PD := by
  intro x hx
  have h := hb x
  rw [block_form,one_pow,one_mul] at h
  rw [block_form]
  have hp := mul_pos (mul_pos (sub_pos.mpr hu.2)
    (add_pos zero_lt_one hu.1)) (hm x hx)
  linarith only [hp,mul_le_mul_of_nonneg_left (sub_nonneg.mp h) (sq_nonneg u)]

theorem full_psd {m : Sym} {v : V3} {u : ℝ} (hb : (m.block v u).PSD) : m.PSD := by
  intro x
  have h := hb x
  rw [block_form] at h
  exact le_trans (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sub_nonneg.mp h)

#print axioms det_update
#print axioms block_pd
end Star4.Sym
