import Star4.Body

open Set
noncomputable section
namespace Star4
set_option maxHeartbeats 1400000

structure V3 where
  x : ℝ
  y : ℝ
  z : ℝ

def V3.nz (v : V3) : Prop := v.x ≠ 0 ∨ v.y ≠ 0 ∨ v.z ≠ 0
def V3.dot (v w : V3) := v.x*w.x+v.y*w.y+v.z*w.z

/-- Diagonal a,b,c and off-diagonal p=M23, q=M13, r=M12. -/
structure Sym where
  a : ℝ
  b : ℝ
  c : ℝ
  p : ℝ
  q : ℝ
  r : ℝ

namespace Sym
def form (m : Sym) (v : V3) : ℝ :=
  m.a*v.x^2 + m.b*v.y^2 + m.c*v.z^2 + 2*(m.p*v.y*v.z+m.q*v.x*v.z+m.r*v.x*v.y)
def det (m : Sym) : ℝ :=
  m.a*m.b*m.c+2*m.p*m.q*m.r-m.a*m.p^2-m.b*m.q^2-m.c*m.r^2
def minor (m : Sym) := m.a*m.b-m.r^2
def PSD (m : Sym) : Prop := ∀ v, 0 ≤ m.form v
def PD (m : Sym) : Prop := ∀ v, v.nz → 0 < m.form v

variable {m : Sym}
lemma PSD.diag (h : m.PSD) : 0 ≤ m.a ∧ 0 ≤ m.b ∧ 0 ≤ m.c := by
  exact ⟨by simpa [form] using h ⟨1,0,0⟩,by simpa [form] using h ⟨0,1,0⟩,
    by simpa [form] using h ⟨0,0,1⟩⟩

lemma PD.psd (h : m.PD) : m.PSD := by
  intro v
  by_cases he : v.nz
  · exact (h v he).le
  simp only [V3.nz,not_or,not_not] at he
  simp [form,he.1,he.2.1,he.2.2]

lemma PD.leading (h : m.PD) : 0 < m.a ∧ 0 < m.minor ∧ 0 < m.det := by
  have ha : 0 < m.a := by simpa [form] using h ⟨1,0,0⟩ (Or.inl one_ne_zero)
  have hk : 0 < m.minor := by
    have hh := h ⟨-m.r,m.a,0⟩ (Or.inr (Or.inl ha.ne'))
    apply pos_of_mul_pos_right _ ha.le
    unfold form at hh
    unfold minor
    dsimp at hh
    linarith only [hh]
  refine ⟨ha,hk,?_⟩
  have hh := h ⟨m.r*m.p-m.b*m.q,m.r*m.q-m.a*m.p,m.minor⟩
    (Or.inr (Or.inr hk.ne'))
  apply pos_of_mul_pos_right _ hk.le
  simp only [form,minor] at hh
  unfold det minor
  linarith only [hh]

theorem sylvester (ha : 0 < m.a) (hk : 0 < m.minor) (hd : 0 < m.det) : m.PD := by
  intro v hv
  let x := m.a*v.x+m.r*v.y+m.q*v.z
  let y := m.minor*v.y+(m.a*m.p-m.r*m.q)*v.z
  have hid : m.a*m.minor*m.form v = m.minor*x^2+y^2+m.a*m.det*v.z^2 := by
    simp only [x,y,form,minor,det]
    ring
  apply pos_of_mul_pos_right _ (mul_pos ha hk).le
  rw [hid]
  have hn := mul_nonneg hk.le (sq_nonneg x)
  by_cases hz : v.z ≠ 0
  · exact add_pos_of_nonneg_of_pos (add_nonneg hn (sq_nonneg y))
      (mul_pos (mul_pos ha hd) (sq_pos_of_ne_zero hz))
  have hz' := not_ne_iff.mp hz
  rw [hz',zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero]
  by_cases hy : v.y ≠ 0
  · have hy' : y ≠ 0 := by simpa only [y,hz',mul_zero,add_zero] using mul_ne_zero hk.ne' hy
    exact add_pos_of_nonneg_of_pos hn (sq_pos_of_ne_zero hy')
  have hy' := not_ne_iff.mp hy
  have hx := hv.resolve_right (not_or.mpr ⟨hy,hz⟩)
  have hx' : x ≠ 0 := by simpa only [x,hz',hy',mul_zero,add_zero] using mul_ne_zero ha.ne' hx
  exact add_pos_of_pos_of_nonneg (mul_pos hk (sq_pos_of_ne_zero hx')) (sq_nonneg _)

theorem PSD.pd (h : m.PSD) (hd : 0 < m.det) : m.PD := by
  have ha : 0 < m.a := by
    refine lt_of_le_of_ne h.diag.1 ?_
    intro he
    have hv := h ⟨m.b+1,-m.r,0⟩
    have hw := h ⟨m.c+1,0,-m.q⟩
    simp only [form,← he] at hv hw
    have hr : m.r = 0 := by
      by_contra hn
      linarith only [hv,mul_pos (add_pos_of_nonneg_of_pos h.diag.2.1 zero_lt_two)
        (sq_pos_of_ne_zero hn)]
    have hq : m.q = 0 := by
      by_contra hn
      linarith only [hw,mul_pos (add_pos_of_nonneg_of_pos h.diag.2.2 zero_lt_two)
        (sq_pos_of_ne_zero hn)]
    simp [det,← he,hq,hr] at hd
  apply sylvester ha _ hd
  have hk : 0 ≤ m.minor := by
    have hv := h ⟨-m.r,m.a,0⟩
    simp only [form] at hv
    apply nonneg_of_mul_nonneg_right _ ha
    unfold minor
    linarith only [hv]
  refine lt_of_le_of_ne hk ?_
  intro he
  have hl : m.a*m.det = m.minor*(m.a*m.c-m.q^2)-(m.a*m.p-m.q*m.r)^2 := by
    unfold det minor; ring
  rw [← he,zero_mul] at hl
  linarith only [hl,mul_pos ha hd,sq_nonneg (m.a*m.p-m.q*m.r)]

lemma PSD.det_nn (h : m.PSD) : 0 ≤ m.det := by
  let f := fun t : ℝ => (Sym.mk (m.a+t) (m.b+t) (m.c+t) m.p m.q m.r).det
  have hc : Continuous f := by
    simp only [f,det]
    repeat' first | exact continuous_const | exact continuous_id | apply Continuous.add |
      apply Continuous.sub | apply Continuous.mul | apply Continuous.neg
  have hs : Ioo (0:ℝ) 1 ⊆ {t | 0 ≤ f t} := by
    intro t ht
    have hp : (Sym.mk (m.a+t) (m.b+t) (m.c+t) m.p m.q m.r).PD := by
      intro v hv
      have hsum : 0 < v.x^2+v.y^2+v.z^2 := by
        rcases hv with hv|hv|hv <;>
          linarith only [sq_nonneg v.x,sq_nonneg v.y,sq_nonneg v.z,sq_pos_of_ne_zero hv]
      have hh := h v
      simp only [form] at hh ⊢
      linarith only [hh,mul_pos ht.1 hsum]
    exact hp.leading.2.2.le
  have hi := closure_minimal hs (isClosed_le continuous_const hc)
  rw [closure_Ioo zero_ne_one] at hi
  have hz : 0 ≤ f 0 := hi ⟨le_rfl,zero_le_one⟩
  simpa [f,det] using hz

#print axioms sylvester
#print axioms PSD.pd
#print axioms PSD.det_nn
end Sym
end Star4
