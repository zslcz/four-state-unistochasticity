import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Audit of the geometric steps. The lemmas expose exactly which analytic
    and algebraic inputs are used. This is not a formalization of the full
    unistochastic star-shapedness theorem. -/
namespace GeometryAudit

open Set
set_option maxHeartbeats 1000000

/- 1. Differentiate only the smooth majorant. The lower envelope need not
   be differentiable. The same lemma applies to a two-sided feasible curve. -/
theorem touching_upper {F K : ℝ → ℝ} {z a : ℝ}
    (hmin : IsLocalMin F z) (hdom : ∀ t, F t ≤ K t)
    (he : F z = K z) (hd : HasDerivAt K a z) : a = 0 := by
  have hh : IsLocalMin K z := by
    filter_upwards [hmin] with t ht
    change K z ≤ K t
    rw [← he]
    exact le_trans ht (hdom t)
  exact hh.hasDerivAt_eq_zero hd

theorem ball_exit {g t k : ℝ} (_hg : 0 < g) (ht : 0 < t) (he : t*k < 2*g) :
    -2*t*g + t^2*k < 0 := by
  linarith only [mul_lt_mul_of_pos_left he ht]

theorem normal_balance {a b c eta gamma slope : ℝ}
    (hr : eta = -(a+b+c)) (hg : gamma = -(b+c))
    (ht : a - gamma*(slope/2) = 0) :
    a = gamma-eta ∧ gamma*(slope-2) = -2*eta := by
  constructor <;> linarith only [hr,hg,ht]

/- 3 and 5. One sign on any preconnected parameter set. -/
theorem same_sign {X : Type*} [TopologicalSpace X] {s : Set X}
    (hs : IsPreconnected s) {x y : X} (hx : x ∈ s) (hy : y ∈ s)
    {f : X → ℝ} (hf : ContinuousOn f s) (hne : ∀ z ∈ s, f z ≠ 0) :
    0 < f x * f y := by
  rcases lt_or_gt_of_ne (hne x hx) with h | h
  · have hy' : f y < 0 := by
      by_contra hn
      obtain ⟨z, hz, he⟩ := hs.intermediate_value hx hy hf
        (show (0 : ℝ) ∈ Icc (f x) (f y) from ⟨h.le,le_of_not_gt hn⟩)
      exact hne z hz he
    exact mul_pos_of_neg_of_neg h hy'
  · have hy' : 0 < f y := by
      by_contra hn
      obtain ⟨z, hz, he⟩ := hs.intermediate_value hy hx hf
        (show (0 : ℝ) ∈ Icc (f y) (f x) from ⟨le_of_not_gt hn,h.le⟩)
      exact hne z hz he
    exact mul_pos h hy'

theorem forbidden_boundary {p f g u : ℝ}
    (he : p-u^2*f = 0 ∨ p-u^2*g = 0)
    (hne : ¬ (p-u^2*f = 0 ∧ p-u^2*g = 0)) : f-g ≠ 0 := by
  intro h
  have hh := sub_eq_zero.mp h
  apply hne
  rcases he with hx | hx
  · exact ⟨hx,by rw [← hh]; exact hx⟩
  · exact ⟨by rw [hh]; exact hx,hx⟩

theorem outside_cut {a b l h t : ℝ} (ha : a < 0) (hb : 0 < b)
    (hleft : a*(l+h*a) < 0) (hright : b*(l+h*b) < 0) (ht : b ≤ t) :
    h < 0 ∧ t*(l+h*t) < 0 := by
  have hl : 0 < l+h*a := by
    by_contra hn
    exact (not_lt.mpr (mul_nonneg_of_nonpos_of_nonpos ha.le (le_of_not_gt hn))) hleft
  have hr : l+h*b < 0 := by
    by_contra hn
    exact (not_lt.mpr (mul_nonneg hb.le (le_of_not_gt hn))) hright
  have hn : h < 0 := by
    by_contra he
    have hab := le_trans ha.le hb.le
    linarith only [hl,hr,mul_le_mul_of_nonneg_left hab (le_of_not_gt he)]
  refine ⟨hn,mul_neg_of_pos_of_neg (lt_of_lt_of_le hb ht) ?_⟩
  linarith only [hr,mul_le_mul_of_nonpos_left ht hn.le]

theorem no_zero_beyond {a b l h t : ℝ} (ha : a < 0) (hb : 0 < b)
    (hleft : a*(l+h*a) < 0) (hright : b*(l+h*b) < 0)
    (he : t*(l+h*t) = 0) : a < t ∧ t < b := by
  constructor
  · by_contra hn
    have h' := outside_cut (a := -b) (b := -a) (t := -t) (l := -l) (h := h)
      (neg_neg_of_pos hb) (neg_pos.mpr ha) (by linarith only [hright])
      (by linarith only [hleft]) (neg_le_neg (le_of_not_gt hn))
    linarith only [he,h'.2]
  · by_contra hn
    exact (ne_of_lt (outside_cut ha hb hleft hright (le_of_not_gt hn)).2) he

/- 4. The median construction is checked without a Schur-complement
   library, by completing squares around the normalized kernel. -/
theorem arc_completion {a b c h k w p q : ℝ}
    (hi : a+h*(h+k*p+w*q) = 0)
    (hj : b*p+k*(h+k*p+w*q) = 0)
    (hk : c*q+w*(h+k*p+w*q) = 0) (x y z : ℝ) :
    a*x^2+b*y^2+c*z^2+(h*x+k*y+w*z)^2 =
       b*(y-p*x)^2+c*(z-q*x)^2+(k*(y-p*x)+w*(z-q*x))^2 := by
  linarith only [congrArg (fun u : ℝ => x^2*u) hi,
    congrArg (fun u : ℝ => (2*x*y-p*x^2)*u) hj,
    congrArg (fun u : ℝ => (2*x*z-q*x^2)*u) hk]

theorem median_hit {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    (h : f 0 ≤ 0 ∧ 0 ≤ f 1) : ∃ t ∈ Icc (0:ℝ) 1, f t = 0 :=
  intermediate_value_Icc zero_le_one hf h

/- 5. All inputs of the endpoint swap are scalars. No chosen square roots. -/
theorem cut_minors (E u v b c d t : ℝ) :
    let P := E*u*v+2*b*c*d-E*b^2-u*c^2-v*d^2
    let H := E*v-c^2
    let K := E*u-d^2
    let L := c*d-E*b
    H*K-L^2 = E*P ∧
    (E*(v-t)-c^2 = H-E*t) ∧ (E*(u+t)-d^2 = K+E*t) ∧
    E*(u+t)*(v-t)+2*b*c*d-E*b^2-(u+t)*c^2-(v-t)*d^2 =
      P+(H-K)*t-E*t^2 := by
  dsimp
  refine ⟨?_,?_,?_,?_⟩ <;> ring

theorem swap {a b c E u v : ℝ} (he : 0 < E) (huv : u < v)
    (hu : (a-E*u)*(b+E*u) = c^2) (hv : (a-E*v)*(b+E*v) = c^2) :
    a-E*u = b+E*v ∧ a-E*v = b+E*u ∧ a-E*v < a-E*u := by
  have h : (E*(v-u))*((a-b)-E*(v+u)) = 0 := by linarith only [hu,hv]
  have hn := (mul_eq_zero.mp h).resolve_left (mul_pos he (sub_pos.mpr huv)).ne'
  refine ⟨?_,?_,?_⟩ <;> linarith only [hn,mul_lt_mul_of_pos_left huv he]

theorem endpoint_row {E u v b c d t x y z : ℝ}
    (hdet : E*(u+t)*(v-t)+2*b*c*d-E*b^2-(u+t)*c^2-(v-t)*d^2 = 0) :
    (b*c-d*(v-t))*(E*x+d*y+c*z) +
    (E*(v-t)-c^2)*(d*x+u*y+b*z)+(c*d-E*b)*(c*x+b*y+v*z) =
    -t*((E*(v-t)-c^2)*y-(c*d-E*b)*z) := by
  linarith only [congrArg (fun q : ℝ => y*q) hdet]

theorem secant_on_boundary {X : Type*} [TopologicalSpace X] {s : Set X}
    (hs : IsPreconnected s) {x y : X} (hx : x ∈ s) (hy : y ∈ s)
    {f : X → ℝ} (hf : ContinuousOn f s) (hne : ∀ z ∈ s, f z ≠ 0)
    {a b c E u v r t A B C D : ℝ}
    (he : 0 < E) (hc : 0 < c) (hn : u < 0) (hp : 0 < v)
    (hu : (a-E*u)*(b+E*u) = c^2) (hv : (a-E*v)*(b+E*v) = c^2)
    (hle : f x = -u*((a-E*u)*r-c*t))
    (hri : f y = -v*((a-E*v)*r-c*t))
    (hm : a+b-2*c = A*C) (hplus : a+b+2*c = B*D) :
    B*D*(r-t)^2 < A*C*(r+t)^2 := by
  have hs' := same_sign hs hx hy hf hne
  have heq := (swap he (lt_trans hn hp) hu hv).2.1
  have hsum : (a-E*u)+(a-E*v)=a+b := by linarith only [heq]
  have hmul : (a-E*u)*(a-E*v)=c^2 := by rw [heq]; exact hu
  have hid : 4*(f x*f y) =
      ((-u)*v*c)*((a+b-2*c)*(r+t)^2-(a+b+2*c)*(r-t)^2) := by
    rw [hle,hri]
    linarith only [congrArg (fun q : ℝ => 4*u*v*r^2*q) hmul,
                congrArg (fun q : ℝ => 4*u*v*c*r*t*q) hsum]
  rw [hm,hplus] at hid
  have hw := mul_pos (mul_pos (neg_pos.mpr hn) hp) hc
  by_contra hn'
  have hz := mul_nonpos_of_nonneg_of_nonpos hw.le (sub_nonpos.mpr (le_of_not_gt hn'))
  linarith only [hs',hid,hz]

/- 6. Second intersection in direction n, Q(t n)=t(L-t H).
   The final lemma passes through a tangent direction by continuity. -/
theorem transverse_direction {H L M E t k D : ℝ}
    (hh : 0 < H) (hl : L ≠ 0) (ht : H*t = L)
    (hk : 0 ≤ k) (hd : 0 ≤ D)
    (he : k*D = t^2*(M+t*E)) :
    0 ≤ H*M+L*E := by
  have ht0 : t ≠ 0 := by
    intro h
    exact hl (by rw [← ht,h,mul_zero])
  have h : 0 ≤ M+t*E := by
    by_contra hn
    have hn' := mul_neg_of_pos_of_neg (sq_pos_of_ne_zero ht0) (lt_of_not_ge hn)
    linarith only [hn',he,mul_nonneg hk hd]
  linarith only [mul_nonneg hh.le h,congrArg (fun q : ℝ => q*E) ht]

theorem tangent_limit {f : ℝ → ℝ} (hc : Continuous f)
    (hne : ∀ x : ℝ, x ≠ 0 → 0 ≤ f x) : 0 ≤ f 0 := by
  by_contra hn
  have hnb : {x : ℝ | f x < 0} ∈ nhds (0:ℝ) :=
    (isOpen_lt hc continuous_const).mem_nhds (lt_of_not_ge hn)
  obtain ⟨a,b,hab,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hnb
  obtain ⟨x,hx,hxb⟩ := exists_between hab.2
  have hh : f x < 0 := hsub ⟨lt_trans hab.1 hx,hxb⟩
  exact (not_lt.mpr (hne x hx.ne')) hh


#print axioms touching_upper
#print axioms ball_exit
#print axioms normal_balance
#print axioms same_sign
#print axioms forbidden_boundary
#print axioms outside_cut
#print axioms no_zero_beyond
#print axioms arc_completion
#print axioms median_hit
#print axioms cut_minors
#print axioms swap
#print axioms endpoint_row
#print axioms secant_on_boundary
#print axioms transverse_direction
#print axioms tangent_limit


/- The new page 3 argument. A forbidden multiplier leaves exactly one
   singular block at each cut-boundary point. If Q is negative at one
   point of the connected boundary, the quadratic along the full chord
   stays negative outside that chord. -/
theorem outside_on_boundary {X : Type*} [TopologicalSpace X]
    {s : Set X} (hs : IsPreconnected s) {x y z : X}
    (hx : x ∈ s) (hy : y ∈ s) (hz : z ∈ s)
    {P F G : X → ℝ} {u : ℝ}
    (hq : ContinuousOn (fun a => F a-G a) s)
    (hleft : ∀ a ∈ s, P a-u^2*F a=0 ∨ P a-u^2*G a=0)
    (hno : ∀ a ∈ s, ¬(P a-u^2*F a=0 ∧ P a-u^2*G a=0))
    (hori : F z-G z < 0)
    {a b l h t : ℝ} (ha : a < 0) (hb : 0 < b) (ht : b ≤ t)
    (hxq : F x-G x = a*(l+h*a)) (hyq : F y-G y = b*(l+h*b)) :
    h < 0 ∧ t*(l+h*t) < 0 := by
  have hne : ∀ w ∈ s, F w-G w ≠ 0 :=
    fun w hw => forbidden_boundary (hleft w hw) (hno w hw)
  have hneg (w : X) (hw : w ∈ s) : F w-G w < 0 := by
    by_contra hn
    have pp : 0 < (F z-G z)*(F w-G w) := same_sign hs hz hw hq hne
    exact (not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg hori.le (le_of_not_gt hn))) pp
  exact outside_cut ha hb (hxq ▸ hneg x hx) (hyq ▸ hneg y hy) ht

/- A continuous formula for the arc, valid even at parameters 0 and 1.
   D is the common positive denominator used for the kernel vector. -/
theorem arc_kernel {i j k L t T D : ℝ}
    (he : D = (1-t)*j^2+t*k^2+t*(1-t)*L)
    (hr : (L-T)*D=i^2*t*(1-t)*L) :
    let y := -i*j*(1-t)
    let z := -i*k*t
    let w := i*D+j*y+k*z
    (T-L)*D+i*w=0 ∧ (t*L)*y+j*w=0 ∧ ((1-t)*L)*z+k*w=0 := by
  dsimp
  rw [he] at hr ⊢
  refine ⟨?_,?_,?_⟩
  · linarith only [hr]
  · ring
  · ring

theorem row_nonzero {w g h : ℝ} (he : w^2=h*g) (hh : 0 < h) (hg : 0 < g) :
    w ≠ 0 := by
  intro hw
  exact (mul_pos hh hg).ne' (by simpa [hw] using he.symm)

/- Eliminating the multiplier from both determinant gradients. -/
theorem positive_multiplier {alpha dx dy dq : ℝ}
    (hx : 0 < dx) (hq : 0 < dq)
    (he : dy-dx=dq) (hm : alpha*dy=dx) : 0 < alpha ∧ alpha < 1 := by
  have hy : 0 < dy := by linarith only [hx,hq,he]
  constructor
  · by_contra hn
    linarith only [mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hn) hy.le,hm,hx]
  · by_contra hn
    linarith only [mul_le_mul_of_nonneg_right (le_of_not_gt hn) hy.le,hm,he,hq]

#print axioms outside_on_boundary
#print axioms arc_kernel
#print axioms row_nonzero
#print axioms positive_multiplier

/- Independent check of (11)-(12) by containment. Here K is the
   intersection of both semidefinite regions and Y is the second one. -/
theorem nested_domain {T : Type*} [TopologicalSpace T] {K Y : Set T}
    (hk : IsClosed K) (hi : IsPreconnected (interior Y))
    (hd : Y ⊆ closure (interior Y))
    (hb : (interior Y ∩ interior K).Nonempty)
    (he : ∀ x ∈ frontier K, x ∉ interior Y) : Y ⊆ K := by
  have hcover : interior Y ⊆ interior K ∪ Kᶜ := by
    intro x hx
    by_cases hm : x ∈ K
    · left
      by_contra hn
      exact he x ⟨subset_closure hm,hn⟩ hx
    · exact Or.inr hm
  have hsub : interior Y ⊆ K := by
    intro x hx
    by_contra hn
    obtain ⟨y,_,hy,hy'⟩ := hi (interior K) (Kᶜ) isOpen_interior
      hk.isOpen_compl hcover hb ⟨x,hx,hn⟩
    exact hy' (interior_subset hy)
  exact hd.trans (closure_minimal hsub hk)

/- If the two derivative tests follow the inclusion, alpha > 1 fails
   at the explicit direction with gain 2*alpha and loss 1+alpha. -/
theorem nested_slope {a : ℝ}
    (ht : ∀ k x : ℝ, 0 < k → 0 < k+x → 0 ≤ k+a*x) : a ≤ 1 := by
  by_contra hn
  have ha := lt_of_not_ge hn
  have h := ht (2*a) (-(1+a)) (by linarith) (by linarith)
  linarith only [h, mul_pos (show 0 < a by linarith) (sub_pos.mpr ha)]

theorem schur_swap {a b c : ℝ}
    (h : ∀ x y : ℝ, 0 ≤ a*x^2+2*c*x*y+b*y^2) :
    ∀ x y : ℝ, 0 ≤ (a+(b-a))*x^2+2*c*x*y+(b-(b-a))*y^2 := by
  intro x y
  linarith only [h y x]

theorem nested_secant {a b X Y t : ℝ} (hn : t ≠ 0)
    (hy : b*t-Y*t^2=0) (hx : 0 ≤ a*b*t-X*t^2) : 0 ≤ a*Y-X := by
  by_contra h
  have hneg := mul_neg_of_neg_of_pos (lt_of_not_ge h) (sq_pos_of_ne_zero hn)
  linarith only [hneg,hx,congrArg (fun q : ℝ => a*q) hy]

#print axioms nested_domain
#print axioms nested_slope
#print axioms schur_swap
#print axioms nested_secant

end GeometryAudit
