import Star4.Cycle
open BoundarySecants
noncomputable section
namespace Star4
set_option maxHeartbeats 1700000

def crossL (d r s : V3) : ℝ :=
  d.x*(r.y*r.z+s.y*s.z)+d.y*(r.z*r.x+s.z*s.x)+d.z*(r.x*r.y+s.x*s.y)
def ell (d r s : V3) (E μ : ℝ) :=
  (E*r.x+(d.x*d.y+d.z)*r.y+(d.x*d.z+d.y)*r.z)^2 -
  (E*s.x+(d.x*d.y-d.z)*s.y+(d.x*d.z-d.y)*s.z)^2 -
  E*(μ+2*crossL d r s+(d.dot r)^2-(d.dot s)^2)

structure EqualDiff (r s : V3) (μ : ℝ) : Prop where
  x : r.x^2=s.x^2+μ
  y : r.y^2=s.y^2+μ
  z : r.z^2=s.z^2+μ
theorem EqualDiff.rotate {r s : V3} {μ : ℝ} (h : EqualDiff r s μ) :
    EqualDiff r.cyc s.cyc μ := ⟨h.y,h.z,h.x⟩

structure Weak (m : Sym) (d r s : V3) (μ : ℝ) : Prop where
  x : 0 ≤ ell d r s m.a μ
  y : 0 ≤ ell d.cyc r.cyc s.cyc m.b μ
  z : 0 ≤ ell d.cyc.cyc r.cyc.cyc s.cyc.cyc m.c μ

private theorem index_sign {m : Sym} {d r s : V3} {μ : ℝ}
    (hs : Spec m d.x d.y d.z) (hg : Gap d.x d.y d.z m.a s.y s.z)
    (he : EqualDiff r s μ) (hw : 0 ≤ ell d r s m.a μ) :
    ∃ p : ℝ, d.x*p=d.x*(r.y*r.z+s.y*s.z)+(1+d.x^2-m.a)*μ/2 ∧
      (0 ≤ r.y*r.z → μ < 0) ∧ (μ < 0 → p ≤ 0) := by
  have ha := hs.ha
  have hb := hs.hb
  have hc := hs.hc
  let x := (m.a-d.y^2-d.z^2)/(2*d.y*d.z)
  let y := (1+d.x^2-m.a)/(2*d.x)
  have hxc := mul_pos (mul_pos zero_lt_two hb) hc
  have hyc := mul_pos zero_lt_two ha
  have ex : 2*d.y*d.z*x=m.a-d.y^2-d.z^2 := by dsimp only [x]; field_simp [hxc.ne']
  have ey : 2*d.x*y=1+d.x^2-m.a := by dsimp only [y]; field_simp [hyc.ne']
  have hx : 1 < x := by
    apply (lt_div_iff hxc).mpr
    linarith only [hg.low]
  have hy : 1 < y := by
    apply (lt_div_iff hyc).mpr
    linarith only [hg.high]
  have hg' : 0 < 2*(x*y+1)*(s.y*s.z)-(x+y)*(s.y^2+s.z^2) := by
    have hp : 0 < 8*d.x*d.y*d.z := mul_pos (mul_pos (mul_pos (by norm_num) ha) hb) hc
    apply pos_of_mul_pos_right _ hp.le
    rw [← unscaled_gap]
    have ha1 : 2*d.y*d.z*(x-1)=m.a-(d.y+d.z)^2 := by linarith only [ex]
    have ha2 : 2*d.y*d.z*(x+1)=m.a-(d.y-d.z)^2 := by linarith only [ex]
    have hb1 : 2*d.x*(y-1)=(1-d.x)^2-m.a := by linarith only [ey]
    have hb2 : 2*d.x*(y+1)=(1+d.x)^2-m.a := by linarith only [ey]
    rw [ha1,ha2,hb1,hb2]
    exact sub_pos.mpr hg.strict
  let l := (1-x*y)*μ+(s.y^2+s.z^2)-x*(r.y*r.z+s.y*s.z)+y*(r.y*r.z-s.y*s.z)
  have hl : 0 ≤ l := by
    have hh : 0 < 4*d.x*d.y*d.z := mul_pos (mul_pos (mul_pos (by norm_num) ha) hb) hc
    apply nonneg_of_mul_nonneg_right _ hh
    have hid := diagonal_expansion d.x d.y d.z m.a r.x r.y r.z s.x s.y s.z μ he.x he.y he.z
    dsimp only at hid
    unfold ell crossL V3.dot at hw
    rw [hid,← ex,← ey] at hw
    dsimp only [l]
    linarith only [hw]
  refine ⟨r.y*r.z+s.y*s.z+y*μ,?_,
    pair_sign hx hy (hg.product ha hb hc) hg' (square_relation he.y he.z) (l:=l) rfl hl⟩
  rw [← ey]
  ring

/-- Equation (17) directly from the three unscaled secant and contact inequalities. -/
theorem terminal {m : Sym} {d r s : V3} {μ : ℝ} (hs : Spec m d.x d.y d.z)
    (hg : ThreeGaps m d s) (he : EqualDiff r s μ) (hw : Weak m d r s μ) :
    μ + crossL d r s ≤ 0 := by
  obtain ⟨p,hp,hi⟩ := index_sign hs hg.x he hw.x
  obtain ⟨q,hq,hj⟩ := index_sign (d:=d.cyc) (s:=s.cyc) (r:=r.cyc) hs.cyc hg.y he.rotate hw.y
  obtain ⟨u,hu,hk⟩ := index_sign (d:=d.cyc.cyc) (s:=s.cyc.cyc) (r:=r.cyc.cyc) hs.cyc.cyc hg.z he.rotate.rotate hw.z
  refine aggregate (r:=r.x) (s:=r.y) (t:=r.z) hs.ha hs.hb hs.hc hi hj hk ?_
  have hv := congrArg (fun z : ℝ => μ*z) hs.trace
  simp only [V3.cyc,Sym.cyc] at hq hu hv
  unfold crossL
  linarith only [hp,hq,hu,hv]

theorem finish {m : Sym} {d g v r : V3} {t μ : ℝ} (hs : Spec m d.x d.y d.z)
    (hm : m.PD) (hb : m.Barrier g) (hv : m.act v=g) (ht : t ≠ 0)
    (he : EqualDiff r (scale t v) μ) (hw : Weak m d r (scale t v) μ)
    (hr : 0 < μ+crossL d r (scale t v)) : False := by
  have hg := three_secants hs hm hb hv
  have hh : ThreeGaps m d (scale t v) := ⟨hg.x.scale ht,hg.y.scale ht,hg.z.scale ht⟩
  exact (not_lt.mpr (terminal hs hh he hw)) hr

#print axioms terminal
#print axioms finish
end Star4
