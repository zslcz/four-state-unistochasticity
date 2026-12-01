import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace HardSectorSOS

noncomputable section

def quadratic (a b c u v w : ℝ) := a*v*w+b*w*u+c*u*v

def gramValue (a b c d e f h₁ h₂ h₃ t u v w : ℝ) :=
  a*d*(v*w)^2+b*e*(w*u)^2+c*f*(u*v)^2
  +(b*f+c*e+h₁-t)*(w*u)*(u*v)
  +(c*d+a*f+h₂-t)*(u*v)*(v*w)
  +(a*e+b*d+h₃-t)*(v*w)*(w*u)

/-- Every choice of the free off-diagonal parameter represents the same
    binary quartic on the plane of trace-zero increments. -/
theorem product_gram (a b c d e f h₁ h₂ h₃ t u v w : ℝ) (h : u+v+w=0) :
    quadratic a b c u v w * quadratic d e f u v w
      +(h₁*u+h₂*v+h₃*w)*u*v*w = gramValue a b c d e f h₁ h₂ h₃ t u v w := by
  calc
    _ = gramValue a b c d e f h₁ h₂ h₃ t u v w+t*u*v*w*(u+v+w) := by
      unfold quadratic gramValue
      ring
    _ = _ := by rw [h]; ring

private theorem strict_quadratic {a b c : ℝ} (hc : 0<c) (h : b^2<4*a*c) (r : ℝ) :
    0<a+b*r+c*r^2 := by
  have hpos := add_pos_of_pos_of_nonneg (sub_pos.mpr h) (sq_nonneg (2*c*r+b))
  have he : 4*a*c-b^2+(2*c*r+b)^2 = 4*c*(a+b*r+c*r^2) := by ring
  rw [he] at hpos
  exact (mul_pos_iff_of_pos_left (by linarith : 0<4*c)).mp hpos

/-- Two rank-one test vectors cancel the free parameter. -/
theorem two_vector_bound {a b c d h k t u v : ℝ} (hb : 0<b) (hd : 0<d)
    (hu : 0<u) (hv : 0<v) (h₁ : (h-t)^2<4*a*b) (h₂ : (k-t)^2<4*c*d) :
    0<(h-k)*u*v+a*v+b*u^2*v+c*u+d*v^2*u := by
  have p := strict_quadratic hb h₁ u
  have q := strict_quadratic hd h₂ (-v)
  have qq : 0<c-(k-t)*v+d*v^2 := by nlinarith only [q]
  calc
    0 < (a+(h-t)*u+b*u^2)*v+(c-(k-t)*v+d*v^2)*u :=
      add_pos (mul_pos p hv) (mul_pos qq hu)
    _ = _ := by ring

/-- Explicit direction giving a strictly negative selector when its
    discriminant and its first axial coefficient are positive. -/
theorem selector_witness (a b c : ℝ) (ha : 0<a) (h : 0<(a+b-c)^2-4*a*b) :
    -quadratic a b c (2*a) (-(a+b-c)) (b-a-c)<0 := by
  have he : -quadratic a b c (2*a) (-(a+b-c)) (b-a-c) =
    -a*((a+b-c)^2-4*a*b) := by unfold quadratic; ring
  rw [he]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos ha) h

/-- The difference quotient of the second axial factor is positive once
    the varying absolute kernel entry exceeds the other one. -/
theorem fibre_monotone {a x y c k e : ℝ} (ha : 0<a) (hx : a<x)
    (hy : x<y) (hc : 0<c) (he : e^2=1) :
    0<x*(c*(y-e*a)^2-y*k)-y*(c*(x-e*a)^2-x*k) := by
  have hxy := mul_lt_mul_of_pos_left (lt_trans hx hy) (lt_trans ha hx)
  have hax := mul_lt_mul_of_pos_right hx ha
  have hp := mul_pos (mul_pos hc (sub_pos.mpr hy)) (show 0<x*y-a^2 by
    nlinarith only [hxy,hax])
  have ident : x*(c*(y-e*a)^2-y*k)-y*(c*(x-e*a)^2-x*k)
      = c*(y-x)*(x*y-e^2*a^2) := by ring
  rwa [ident,he,one_mul]

/-- On a bounded component with constant acceptance, a root of the derivative
    can represent any accepted point when the boundary polynomial vanishes at both ends. -/
theorem critical_representative {p dp : ℝ → ℝ} {lo hi : ℝ} (hab : lo<hi)
    (hc : ContinuousOn p (Set.Icc lo hi)) (hdiff : ∀ x ∈ Set.Ioo lo hi, HasDerivAt p (dp x) x)
    (hlo : p lo=0) (hhi : p hi=0) (accept : ℝ → Prop)
    (same : ∀ x ∈ Set.Ioo lo hi, ∀ y ∈ Set.Ioo lo hi, accept x → accept y) :
    (∃ x ∈ Set.Ioo lo hi, accept x) ↔
    ∃ y ∈ Set.Ioo lo hi, dp y=0 ∧ accept y := by
  constructor
  · rintro ⟨x,hx,ok⟩
    obtain ⟨y,hy,hd⟩ := exists_hasDerivAt_eq_zero hab hc (hlo.trans hhi.symm) hdiff
    exact ⟨y,hy,hd,same x hx y hy ok⟩
  · rintro ⟨y,hy,_,ok⟩
    exact ⟨y,hy,ok⟩

end
end HardSectorSOS
