import Star4.Barrier
open Set
noncomputable section
namespace Star4
set_option maxHeartbeats 1300000

structure Gap (a b c E y z : ℝ) : Prop where
  low : (b+c)^2 < E
  high : E < (1-a)^2
  strict : (E-(b-c)^2)*((1+a)^2-E)*(y-z)^2 <
           (E-(b+c)^2)*((1-a)^2-E)*(y+z)^2

namespace Sym
variable {m : Sym} {g v : V3}

lemma on_boundary (hp : m.PD) {z : Plane} (hz : z ∈ frontier m.region) :
    (m.shift z).det=0 := by
  have he := (body hp).front_mem hz
  exact le_antisymm (le_of_not_gt fun ht => hz.2 ((interior_iff hp he).mpr ht))
    (PSD.det_nn he)

lemma endpoint (v : V3) (t : ℝ) (he : (m.shift (0,t)).det=0) :
    (m.adj.b-m.a*t)*(m.adj.c+m.a*t)=m.adj.p^2 ∧
    ((m.shift (0,t)).adj.act (m.act v)).y =
      -t*((m.adj.b-m.a*t)*v.y-m.adj.p*v.z) := by
  constructor
  · have ht := (m.shift (0,t)).minor_row
    rw [he,mul_zero] at ht
    simp only [adj,shift] at ht ⊢
    linarith only [ht]
  · have ht := congrArg (fun x : ℝ => v.y*x) he
    simp only [shift,det,adj,act] at ht ⊢
    linarith only [ht]

/-- Full secant theorem in the positive orientation. The endpoints,
    nonvanishing of the cofactor row and connectedness are all derived. -/
theorem secant {a b c : ℝ} (hs : Spec m a b c) (hp : m.PD)
    (hb : m.Barrier g) (hv : m.act v=g) : Gap a b c m.a v.y v.z := by
  subst g
  let f := fun z => ((m.shift z).adj.act (m.act v)).y
  have hf : Continuous f := by
    simp only [f,shift,adj,act]
    poly_cont
  have bk := body hp
  have hne : ∀ z ∈ frontier m.region, f z ≠ 0 := by
    intro z hz
    have he := on_boundary hp hz
    have hm : (m.shift z).PSD := bk.front_mem hz
    exact singular_row hm he ((hs.shift z).cofactor (adj_zero_det hm he))
      (hb z hm he)
  obtain ⟨t,ht,hl⟩ := bk.hit (x:=((0,-1) : Plane)) (by simp)
  obtain ⟨u,hu,hr⟩ := bk.hit (x:=((0,1) : Plane)) (by simp)
  have hx : ((0,-t) : Plane) ∈ frontier m.region := by simpa using hl
  have hy : ((0,u) : Plane) ∈ frontier m.region := by simpa using hr
  obtain ⟨e1,e2⟩ := endpoint v (-t) (on_boundary hp hx)
  obtain ⟨e3,e4⟩ := endpoint v u (on_boundary hp hy)
  refine ⟨(hs.bounds hp).1,(hs.bounds hp).2,?_⟩
  exact GeometryAudit.secant_on_boundary bk.connected hx hy hf.continuousOn hne
    hp.leading.1 (hs.cofactor (pd_adj hp).psd) (neg_neg_of_pos ht) hu e1 e3 e2 e4
    hs.ids.2.1 hs.ids.2.2

end Sym

lemma Gap.scale {a b c E y z t : ℝ} (h : Gap a b c E y z) (ht : t ≠ 0) :
    Gap a b c E (t*y) (t*z) := by
  refine ⟨h.low,h.high,?_⟩
  linarith only [mul_lt_mul_of_pos_left h.strict (sq_pos_of_ne_zero ht)]

lemma Gap.product {a b c E y z : ℝ} (h : Gap a b c E y z)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : 0 < y*z := by
  have h1 := sub_pos.mpr h.low
  have h2 := sub_pos.mpr h.high
  have h3 : E-(b+c)^2 < E-(b-c)^2 := by linarith only [mul_pos hb hc]
  have h4 : (1-a)^2-E < (1+a)^2-E := by linarith only [ha]
  have hh := mul_le_mul h3.le h4.le h2.le (h1.trans h3).le
  have hm := lt_of_le_of_lt (mul_le_mul_of_nonneg_right hh (sq_nonneg (y-z))) h.strict
  have hv := lt_of_mul_lt_mul_left hm (mul_pos h1 h2).le
  linarith only [hv]

#print axioms Sym.secant
end Star4
