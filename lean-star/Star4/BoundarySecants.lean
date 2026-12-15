import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Scalar implications of the boundary-secant argument, 2026-12-14.
    The Gram reconstruction, global contact and regularity are not assumed formalized. -/
namespace BoundarySecants

set_option maxHeartbeats 1500000

theorem endpoint_gap {m n s t A B C D : ℝ}
    (hj : 0 < m*s-n*t) (hk : 0 < m*t-n*s)
    (hl : (m-n)^2 = A*C) (hu : (m+n)^2 = B*D) :
    B*D*(s-t)^2 < A*C*(s+t)^2 := by
  have h : (m-n)^2*(s+t)^2-(m+n)^2*(s-t)^2 =
      4*((m*s-n*t)*(m*t-n*s)) := by ring
  rw [hl, hu] at h
  linarith only [h, mul_pos hj hk]

theorem two_factors {p q r s : ℝ}
    (hp : 0 ≤ p) (_hq : 0 ≤ q) (_hr : 0 ≤ r) (hs : 0 ≤ s)
    (hprod : p*r < q*s) (hsame : 0 ≤ (p-q)*(r-s)) :
    p ≤ q ∧ r ≤ s := by
  have hor : p < q ∨ r < s := by
    by_contra h
    have hx : q ≤ p := le_of_not_gt (fun e => h (Or.inl e))
    have hy : s ≤ r := le_of_not_gt (fun e => h (Or.inr e))
    exact (not_le.mpr hprod) (mul_le_mul hx hy hs hp)
  rcases hor with h | h
  · refine ⟨h.le, ?_⟩
    by_contra he
    exact (not_lt.mpr hsame)
      (mul_neg_of_neg_of_pos (sub_neg.mpr h) (sub_pos.mpr (lt_of_not_ge he)))
  · refine ⟨?_, h.le⟩
    by_contra he
    exact (not_lt.mpr hsame)
      (mul_neg_of_pos_of_neg (sub_pos.mpr (lt_of_not_ge he)) (sub_neg.mpr h))

theorem one_index {A B C D x y z t s u ell : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hD : C < D)
    (ht : 0 < t^2)
    (hs : 2*(s+u) = t*((y+z)*(1+x))) (hu : 2*(s-u) = t*((y-z)*(1-x)))
    (hsec : B*D*(s-u)^2 < A*C*(s+u)^2)
    (hell : 0 ≤ ell)
    (hfact : 16*ell =
        t^2*((B*(y-z)^2-A*(y+z)^2)*(D*(1-x)^2-C*(1+x)^2))) :
    0 < x ∧ D*(1-x)^2-C*(1+x)^2 ≤ 0 := by
  have hd := lt_trans hC hD
  have hlt : (B*(y-z)^2)*(D*(1-x)^2) < (A*(y+z)^2)*(C*(1+x)^2) := by
    apply lt_of_mul_lt_mul_left _ ht.le
    calc
      _ = B*D*(t*((y-z)*(1-x)))^2 := by ring
      _ = 4*(B*D*(s-u)^2) := by rw [← hu]; ring
      _ < 4*(A*C*(s+u)^2) := by linarith only [hsec]
      _ = A*C*(t*((y+z)*(1+x)))^2 := by rw [← hs]; ring
      _ = _ := by ring
  have hge : 0 ≤ (B*(y-z)^2-A*(y+z)^2)*(D*(1-x)^2-C*(1+x)^2) := by
    by_contra he
    have he' := mul_neg_of_pos_of_neg ht (lt_of_not_ge he)
    linarith only [hfact, hell, he']
  have hv := (two_factors (mul_nonneg hB.le (sq_nonneg _))
    (mul_nonneg hA.le (sq_nonneg _)) (mul_nonneg hd.le (sq_nonneg _))
    (mul_nonneg hC.le (sq_nonneg _)) hlt hge).2
  refine ⟨?_, sub_nonpos.mpr hv⟩
  by_contra hn
  have h1 : 0 < (1-x)^2 := by nlinarith only [le_of_not_gt hn, sq_nonneg x]
  have h2 : (1+x)^2 ≤ (1-x)^2 := by linarith only [le_of_not_gt hn]
  exact (not_lt.mpr hv) (lt_of_le_of_lt (mul_le_mul_of_nonneg_left h2 hC.le)
    (mul_lt_mul_of_pos_right hD h1))

theorem zero_difference {a A B C D s t ell : ℝ}
    (ha : 0 < a) (hA : 0 < A) (hC : 0 < C) (hD : C < D)
    (hsec : B*D*(s-t)^2 < A*C*(s+t)^2)
    (hfact : ell = a*(B*(s-t)^2-A*(s+t)^2)) : ell < 0 := by
  have h : B*(s-t)^2 < A*(s+t)^2 := by
    have he := mul_le_mul_of_nonneg_right hD.le (mul_nonneg hA.le (sq_nonneg (s+t)))
    apply lt_of_mul_lt_mul_left _ (lt_trans hC hD).le
    linarith only [he,hsec]
  rw [hfact]
  exact mul_neg_of_pos_of_neg ha (sub_neg.mpr h)

theorem radial_sign {x y z U V W t mu L : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hU : U ≤ 0) (hV : V ≤ 0) (hW : W ≤ 0)
    (hid : 8*(mu+L) = t^2*(y*z*U+z*x*V+x*y*W)) : mu+L ≤ 0 := by
  have he := add_nonpos (add_nonpos
    (mul_nonpos_of_nonneg_of_nonpos (mul_pos hy hz).le hU)
    (mul_nonpos_of_nonneg_of_nonpos (mul_pos hz hx).le hV))
    (mul_nonpos_of_nonneg_of_nonpos (mul_pos hx hy).le hW)
  linarith only [hid, mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) he]

theorem contradiction {mu L alpha slope eta gamma : ℝ}
    (h : mu+L ≤ 0) (ha : alpha < 1)
    (hg : 0 < gamma) (he : 0 < eta)
    (hball : gamma*(slope-2) = -2*eta)
    (hder : (1-alpha)*(slope-2) = -2*(mu+L)) : False := by
  have hs : slope-2 < 0 := by
    by_contra hn
    linarith only [hball, he, mul_nonneg hg.le (le_of_not_gt hn)]
  linarith only [hder, h, mul_neg_of_pos_of_neg (sub_pos.mpr ha) hs]

#print axioms endpoint_gap
#print axioms two_factors
#print axioms one_index
#print axioms zero_difference
#print axioms radial_sign
#print axioms contradiction


theorem oriented_values {m n x y : ℝ} (hm : n < m) (hn : 0 < n)
    (ha : 0 < m*x-n*y) (hb : 0 < m*y-n*x) : 0 < x ∧ 0 < y := by
  have hp := lt_trans hn hm
  have h : 0 < m^2-n^2 := by
    linarith only [mul_pos (sub_pos.mpr hm) (add_pos hp hn)]
  constructor
  · apply pos_of_mul_pos_right _ h.le
    linarith only [mul_pos hp ha, mul_pos hn hb]
  · apply pos_of_mul_pos_right _ h.le
    linarith only [mul_pos hp hb, mul_pos hn ha]

theorem minors (a b c x : ℝ) :
    let E := x+a^2
    let H := (a*b-c)*(a*c-b)-E*(b*c-a)
    let S := E*(1-x+b^2+c^2)-(a*b-c)^2-(a*c-b)^2
    H = a*(E-b^2-c^2)+b*c*(1-x) ∧
    S-2*H = (E-(b+c)^2)*((1-a)^2-E) ∧
    S+2*H = (E-(b-c)^2)*((1+a)^2-E) := by
  dsimp
  constructor
  · ring
  constructor <;> ring

theorem negative_column (a b c : ℝ) :
    let u := a+b*c
    let v := b+c*a
    let w := c+a*b
    (1+a^2+b^2+c^2)*u*v*w-((u*v)^2+(v*w)^2+(w*u)^2) =
      a*b*c*(1-a-b-c)*(1-a+b+c)*(1+a-b+c)*(1+a+b-c) := by
  dsimp
  ring

theorem exceptional_identity (a b c E x y z : ℝ) :
    let T := b*y+c*z
    let Z := c*y+b*z
    let U := (E-(b-c)^2)*(y-z)^2-(E-(b+c)^2)*(y+z)^2
    ((E*x+a*T+Z)^2-(E*x+a*T-Z)^2-4*E*(a*y*z+x*Z) = a*U) ∧
    ((-E*x+a*T+Z)^2-(E*x+a*T-Z)^2-4*E*(a*y*z-a*x*T) = a*U) := by
  dsimp
  constructor <;> ring

theorem contact_identity (a b c u x y z t : ℝ) :
    let E := u+a^2
    let r := t*(x-y*z)/2
    let p := t*(y-z*x)/2
    let q := t*(z-x*y)/2
    let s := t*(x+y*z)/2
    let f := t*(y+z*x)/2
    let g := t*(z+x*y)/2
    let M := E*r+(a*b+c)*p+(a*c+b)*q
    let N := E*s+(a*b-c)*f+(a*c-b)*g
    let L := a*(p*q+f*g)+b*(q*r+g*s)+c*(r*p+s*f)
    let dif := -t^2*x*y*z + 2*L + (a*r+b*p+c*q)^2-(a*s+b*f+c*g)^2
    16*(M^2-N^2-E*dif) =
      t^2*(((E-(b-c)^2)*(y-z)^2-(E-(b+c)^2)*(y+z)^2)*
      (((1+a)^2-E)*(1-x)^2-((1-a)^2-E)*(1+x)^2)) := by
  dsimp
  ring

theorem slope_identity (a b c u v x y z t : ℝ) :
    let r := t*(x-y*z)/2
    let p := t*(y-z*x)/2
    let q := t*(z-x*y)/2
    let s := t*(x+y*z)/2
    let f := t*(y+z*x)/2
    let g := t*(z+x*y)/2
    let L := a*(p*q+f*g)+b*(q*r+g*s)+c*(r*p+s*f)
    let A := (1+2*a-u)*(1-x)^2-(1-2*a-u)*(1+x)^2
    let B := (1+2*b-v)*(1-y)^2-(1-2*b-v)*(1+y)^2
    let C := (u+v+2*c)*(1-z)^2-(u+v-2*c)*(1+z)^2
    8*(-t^2*x*y*z+L)=t^2*(y*z*A+z*x*B+x*y*C) := by
  dsimp
  ring

#print axioms oriented_values
#print axioms minors
#print axioms negative_column
#print axioms exceptional_identity
#print axioms contact_identity
#print axioms slope_identity


/- Direct proof, without dividing by the common squared difference. -/
theorem unscaled_gap (a b c x y s t : ℝ) :
    (2*b*c*(x-1))*(2*a*(y-1))*(s+t)^2 -
    (2*b*c*(x+1))*(2*a*(y+1))*(s-t)^2 =
    8*a*b*c*(2*(x*y+1)*(s*t) - (x+y)*(s^2+t^2)) := by ring

theorem diagonal_expansion (a b c E r p q s u v mu : ℝ)
    (hr : r^2 = s^2+mu) (hp : p^2 = u^2+mu) (hq : q^2 = v^2+mu) :
    let X := E-b^2-c^2
    let Y := 1+a^2-E
    let L := a*(p*q+u*v)+b*(q*r+v*s)+c*(r*p+s*u)
    let dif := mu+2*L+(a*r+b*p+c*q)^2-(a*s+b*u+c*v)^2
    (E*r+(a*b+c)*p+(a*c+b)*q)^2 -
        (E*s+(a*b-c)*u+(a*c-b)*v)^2-E*dif =
        (4*a*b*c-X*Y)*mu+4*a*b*c*(u^2+v^2) -
        2*a*X*(p*q+u*v)+2*b*c*Y*(p*q-u*v) := by
  dsimp
  have e₁ := congrArg (fun w : ℝ => (E^2-E*a^2)*w) hr
  have e₂ := congrArg (fun w : ℝ => ((a*b+c)^2-E*b^2)*w) hp
  have e₃ := congrArg (fun w : ℝ => ((a*c+b)^2-E*c^2)*w) hq
  dsimp at e₁ e₂ e₃
  linarith only [e₁,e₂,e₃]

theorem square_relation {r s u v mu : ℝ}
    (hr : r^2 = u^2+mu) (hs : s^2 = v^2+mu) :
    (r*s)^2 = (u*v)^2+mu*(u^2+v^2)+mu^2 := by
  rw [mul_pow, hr, hs]
  ring

theorem pair_sign {x y S T R mu l : ℝ}
    (hx : 1 < x) (hy : 1 < y) (hS : 0 < S)
    (hg : 0 < 2*(x*y+1)*S - (x+y)*T)
    (hr : R^2 = S^2+mu*T+mu^2)
    (hdef : l = (1-x*y)*mu+T-x*(R+S)+y*(R-S))
    (hl : 0 ≤ l) :
    (0 ≤ R → mu < 0) ∧ (mu < 0 → R+S+y*mu ≤ 0) := by
  let p := R+S+y*mu
  let q := S-R+x*mu
  have x0 : 0 < x := by linarith only [hx]
  have y0 : 0 < y := by linarith only [hy]
  have xy := add_pos x0 y0
  have x2 : 0 < x^2-1 := by nlinarith only [hx]
  have y2 : 0 < y^2-1 := by nlinarith only [hy]
  have hpq : p*q = -mu*l := by
    dsimp [p,q]
    rw [hdef]
    linarith only [hr]
  have hid : (x^2-1)*p+(y^2-1)*q+(x+y)*l =
      -(2*(x*y+1)*S-(x+y)*T) := by
    dsimp [p,q]
    rw [hdef]
    ring
  have hbad (hp : 0 ≤ p) (hq : 0 ≤ q) : False := by
    linarith only [hg,hid,mul_nonneg x2.le hp,mul_nonneg y2.le hq,mul_nonneg xy.le hl]
  constructor
  · intro hR
    by_contra hn
    have hm : 0 ≤ mu := le_of_not_gt hn
    have ht : 0 < 2*x*S-T := by
      apply pos_of_mul_pos_right _ xy.le
      linarith only [hg, mul_pos x2 hS]
    have hs : R^2 ≤ (S+x*mu)^2 := by
      linarith only [hr,mul_nonneg hm ht.le,mul_nonneg (sq_nonneg mu) x2.le]
    have hpos := add_pos_of_pos_of_nonneg hS (mul_nonneg x0.le hm)
    have hq : 0 ≤ q := by
      dsimp [q]
      by_contra h
      have hc : 0 < R-(S+x*mu) := by linarith only [h]
      linarith only [hs,mul_pos hc (add_pos_of_nonneg_of_pos hR hpos)]
    exact hbad (add_nonneg (add_nonneg hR hS.le) (mul_nonneg y0.le hm)) hq
  · intro hm
    change p ≤ 0
    by_contra hn
    have hp : 0 < p := lt_of_not_ge hn
    apply hbad hp.le
    by_contra hq
    linarith only [hpq,mul_nonneg (neg_pos.mpr hm).le hl,
      mul_neg_of_pos_of_neg hp (lt_of_not_ge hq)]

theorem one_nonnegative_pair (a b c : ℝ) :
    0 ≤ b*c ∨ 0 ≤ c*a ∨ 0 ≤ a*b := by
  by_contra h
  have hb : b*c < 0 := lt_of_not_ge (fun t => h (Or.inl t))
  have hc : c*a < 0 := lt_of_not_ge (fun t => h (Or.inr (Or.inl t)))
  have ha : a*b < 0 := lt_of_not_ge (fun t => h (Or.inr (Or.inr t)))
  have hn := mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg hb hc) ha
  linarith only [hn, sq_nonneg (a*b*c)]

theorem aggregate {r s t a b c p q u mu L : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hi : (0 ≤ s*t → mu < 0) ∧ (mu < 0 → p ≤ 0))
    (hj : (0 ≤ t*r → mu < 0) ∧ (mu < 0 → q ≤ 0))
    (hk : (0 ≤ r*s → mu < 0) ∧ (mu < 0 → u ≤ 0))
    (hsum : a*p+b*q+c*u = mu+L) : mu+L ≤ 0 := by
  have hm : mu < 0 := by
    rcases one_nonnegative_pair r s t with h | h | h
    · exact hi.1 h
    · exact hj.1 h
    · exact hk.1 h
  rw [← hsum]
  exact add_nonpos (add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha.le (hi.2 hm))
    (mul_nonpos_of_nonneg_of_nonpos hb.le (hj.2 hm)))
    (mul_nonpos_of_nonneg_of_nonpos hc.le (hk.2 hm))

#print axioms unscaled_gap
#print axioms diagonal_expansion
#print axioms square_relation
#print axioms pair_sign
#print axioms one_nonnegative_pair
#print axioms aggregate

end BoundarySecants
