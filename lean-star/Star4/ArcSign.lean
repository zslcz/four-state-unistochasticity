import Star4.Arc
open Set
noncomputable section
namespace Star4.Sym
set_option maxHeartbeats 1500000
open Arc
variable {m : Sym} {g : V3} {i j k T : ℝ}

def arcValue (g : V3) (i j k T t : ℝ) :=
  (B j k t+s t*L i j k T t)*g.x-i*j*(1-t)*g.y-i*k*t*g.z

lemma arc_no_zero (hb : m.Barrier g) (hj : j ≠ 0) (hk : k ≠ 0) (hT : 0<T)
    (ht : i^2+j^2+k^2+T=m.a+m.b+m.c) (he : j*k=m.p) (hf : i*k=m.q) (hr : i*j=m.r)
    (t : ℝ) (ht' : t ∈ Icc (0:ℝ) 1) : arcValue g i j k T t ≠ 0 := by
  let l := L i j k T t
  obtain ⟨hl,heq⟩ := solves i hj hk hT ht'
  change (l-T)*(B j k t+s t*l)=i^2*s t*l at heq
  let n := Sym.mk (i^2+T-l) (j^2+t*l) (k^2+(1-t)*l) (j*k) (i*k) (i*j)
  have hn : n.det=0 := by
    have h : n.det = -l*((l-T)*(B j k t+s t*l)-i^2*s t*l) := by
      simp only [n,det,B,s]; ring
    rw [h,heq,sub_self,mul_zero]
  have h1 : 0 < n.b := add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hj)
    (mul_nonneg ht'.1 hl.le)
  have h2 : 0 < n.adj.a := by
    have e : n.adj.a=l*(B j k t+s t*l) := by simp only [n,adj,B,s]; ring
    rw [e]
    exact mul_pos hl (add_pos_of_pos_of_nonneg (Bpos hj hk ht') (mul_nonneg (snn ht') hl.le))
  have hh := compare_barrier hb n (by simp only [n]; linarith only [ht]) he hf hr
    (arc_psd h1 h2 hn) hn
  have he' : n.adj.a*n.adj.form g-(n.adj.act g).x^2 =
      n.det*(n.c*g.y^2-2*n.p*g.y*g.z+n.b*g.z^2) := by
    generalize n=Q
    simp only [adj,act,det,form]; ring
  have hv : (n.adj.act g).x = l*arcValue g i j k T t := by
    simp only [arcValue,n,adj,act,B,s,l]; ring
  intro hz
  rw [hv,hz,hn,mul_zero,zero_mul] at he'
  linarith only [he',mul_pos h2 hh]

lemma arc_sign (hb : m.Barrier g) (hj : j ≠ 0) (hk : k ≠ 0) (hT : 0<T)
    (ht : i^2+j^2+k^2+T=m.a+m.b+m.c) (he : j*k=m.p) (hf : i*k=m.q) (hr : i*j=m.r) :
    0 < (j*(j*g.x-i*g.y))*(k*(k*g.x-i*g.z)) := by
  have hL := cont i hj hk hT
  have hB : Continuous (B j k) := by unfold B; poly_cont
  have hs : Continuous s := by unfold s; poly_cont
  have hc : ContinuousOn (arcValue g i j k T) (Icc (0:ℝ) 1) := by
    have ha : Continuous (fun t : ℝ => i*j*(1-t)*g.y) := by poly_cont
    have hz : Continuous (fun t : ℝ => i*k*t*g.z) := by poly_cont
    exact (((hB.continuousOn.add (hs.continuousOn.mul hL)).mul
      continuousOn_const).sub ha.continuousOn).sub hz.continuousOn
  have h := GeometryAudit.same_sign isPreconnected_Icc
    (show (0:ℝ) ∈ Icc 0 1 from ⟨le_rfl,zero_le_one⟩)
    (show (1:ℝ) ∈ Icc 0 1 from ⟨zero_le_one,le_rfl⟩) hc (arc_no_zero hb hj hk hT ht he hf hr)
  simp only [arcValue,B,s] at h
  linarith only [h]

theorem impossible_arc (hb : m.Barrier g) (hi : i ≠ 0) (hj : j ≠ 0) (hk : k ≠ 0) (hT : 0<T)
    (ht : i^2+j^2+k^2+T=m.a+m.b+m.c) (he : j*k=m.p) (hf : i*k=m.q) (hr : i*j=m.r) :
    False := by
  have x := arc_sign hb hj hk hT ht he hf hr
  have y := arc_sign (i:=j) (cyc_barrier hb) hk hi hT
    (by simp only [cyc]; linarith only [ht])
    (by rw [mul_comm]; exact hf) (by rw [mul_comm]; exact hr) he
  have z := arc_sign (i:=k) (cyc_barrier (cyc_barrier hb)) hi hj hT
    (by simp only [cyc]; linarith only [ht])
    hr (by rw [mul_comm]; exact he) (by rw [mul_comm]; exact hf)
  have hp := mul_pos (mul_pos x y) z
  simp only [V3.cyc] at hp
  have hv := sq_nonneg (i*j*k*(j*g.x-i*g.y)*(k*g.x-i*g.z)*(k*g.y-j*g.z))
  linarith only [hp,hv]

#print axioms impossible_arc
end Star4.Sym
