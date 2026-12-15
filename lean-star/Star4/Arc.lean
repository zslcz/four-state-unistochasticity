import Star4.Cycle
open Set
noncomputable section
namespace Star4.Sym
set_option maxHeartbeats 1500000
variable {m : Sym} {g : V3}

theorem compare_barrier (hb : m.Barrier g) (n : Sym)
    (ht : n.a+n.b+n.c=m.a+m.b+m.c)
    (he : n.p=m.p) (hf : n.q=m.q) (hr : n.r=m.r)
    (hp : n.PSD) (hd : n.det=0) : 0 < n.adj.form g := by
  let w := (n.a-m.a,n.b-m.b)
  have eq : m.shift w=n := by
    conv_rhs => rw [show n=Sym.mk n.a n.b n.c n.p n.q n.r from rfl]
    simp only [shift,w]
    congr 1 <;> linarith only [ht,he,hf,hr]
  rw [← eq] at hp hd ⊢
  exact hb w hp hd

lemma rank_one_impossible (hb : m.Barrier g) (i j k : ℝ)
    (ht : i^2+j^2+k^2=m.a+m.b+m.c) (he : j*k=m.p) (hf : i*k=m.q) (hr : i*j=m.r) : False := by
  let n := Sym.mk (i^2) (j^2) (k^2) (j*k) (i*k) (i*j)
  have hp : n.PSD := by
    intro v
    have h : n.form v=(i*v.x+j*v.y+k*v.z)^2 := by simp only [n,form]; ring
    rw [h]; exact sq_nonneg _
  have hd : n.det=0 := by simp only [n,det]; ring
  have hv : n.adj.form g=0 := by simp only [n,adj,form]; ring
  exact (compare_barrier hb n ht he hf hr hp hd).ne' hv

/-- A rank-two test at a possibly singular matrix. -/
lemma arc_psd (hb : 0 < m.b) (hk : 0 < m.adj.a) (hd : m.det=0) : m.PSD := by
  intro v
  have e : m.b*m.adj.a*m.form v =
      m.adj.a*(m.b*v.y+m.p*v.z+m.r*v.x)^2 +
      (m.adj.a*v.z+(m.b*m.q-m.p*m.r)*v.x)^2 + m.b*m.det*v.x^2 := by
    simp only [adj,form,det]; ring
  apply nonneg_of_mul_nonneg_right _ (mul_pos hb hk)
  rw [e,hd,mul_zero,zero_mul,add_zero]
  exact add_nonneg (mul_nonneg hk.le (sq_nonneg _)) (sq_nonneg _)

namespace Arc
def s (t : ℝ) := t*(1-t)
def B (j k t : ℝ) := (1-t)*j^2+t*k^2
def C (i j k T t : ℝ) := B j k t - s t*(T+i^2)
def D (i j k T t : ℝ) := C i j k T t ^2+4*s t*T*B j k t
def L (i j k T t : ℝ) := 2*T*B j k t/(C i j k T t+Real.sqrt (D i j k T t))

variable {j k T t : ℝ}
lemma Bpos (hj : j ≠ 0) (hk : k ≠ 0) (ht : t ∈ Icc (0:ℝ) 1) : 0 < B j k t := by
  unfold B
  rcases ht.1.eq_or_lt with hz|hp
  · rw [← hz]; simpa using sq_pos_of_ne_zero hj
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) (sq_nonneg _))
    (mul_pos hp (sq_pos_of_ne_zero hk))

lemma snn (ht : t ∈ Icc (0:ℝ) 1) : 0 ≤ s t := mul_nonneg ht.1 (sub_nonneg.mpr ht.2)

lemma den (i : ℝ) (hj : j ≠ 0) (hk : k ≠ 0) (hT : 0<T) (ht : t ∈ Icc (0:ℝ) 1) :
    0<C i j k T t + Real.sqrt (D i j k T t) := by
  have hB := Bpos hj hk ht
  rcases (snn ht).eq_or_lt with hz|hp
  · have h : 0 < C i j k T t := by simpa [C,← hz] using hB
    exact add_pos_of_pos_of_nonneg h (Real.sqrt_nonneg _)
  have h : (C i j k T t)^2 < D i j k T t := by
    exact lt_add_of_pos_right _ (mul_pos (mul_pos (mul_pos (by norm_num) hp) hT) hB)
  have hd := Real.sq_sqrt ((sq_nonneg _).trans h.le)
  by_contra! hn
  have hle : Real.sqrt (D i j k T t) ≤ - C i j k T t := by linarith only [hn]
  linarith only [hd,h,pow_le_pow_left (Real.sqrt_nonneg _) hle 2]

lemma solves (i : ℝ) (hj : j ≠ 0) (hk : k ≠ 0) (hT : 0<T) (ht : t ∈ Icc (0:ℝ) 1) :
    0 < L i j k T t ∧
    (L i j k T t-T)*(B j k t+s t*L i j k T t)=i^2*s t*L i j k T t := by
  have hden := den i hj hk hT ht
  have hB := Bpos hj hk ht
  have hd : 0 ≤ D i j k T t := add_nonneg (sq_nonneg _)
    (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (snn ht)) hT.le) hB.le)
  let x := L i j k T t
  let y := Real.sqrt (D i j k T t)
  let c := C i j k T t
  have he : x*(c+y)=2*T*B j k t := div_mul_cancel₀ _ hden.ne'
  have hv : y^2=c^2+4*s t*T*B j k t := Real.sq_sqrt hd
  have hm : x*(y-c)=2*x^2*s t := by
    apply mul_right_cancel₀ (show c+y ≠ 0 from hden.ne')
    linarith only [congrArg (fun r : ℝ => x*r) hv,congrArg (fun r : ℝ => 2*x*s t*r) he]
  refine ⟨div_pos (mul_pos (mul_pos zero_lt_two hT) hB) hden,?_⟩
  change (x-T)*(B j k t+s t*x)=i^2*s t*x
  simp only [c,C] at he hm
  linarith only [he,hm]

lemma cont (i : ℝ) (hj : j ≠ 0) (hk : k ≠ 0) (hT : 0<T) :
    ContinuousOn (L i j k T) (Icc (0:ℝ) 1) := by
  have hB : Continuous (B j k) := by unfold B; poly_cont
  have hC : Continuous (C i j k T) := by unfold C B s; poly_cont
  have hD : Continuous (D i j k T) := by unfold D C B s; poly_cont
  exact (continuous_const.mul hB).continuousOn.div
    (hC.add (Real.continuous_sqrt.comp hD)).continuousOn
    (fun _ ht => (den i hj hk hT ht).ne')

end Arc
end Star4.Sym
