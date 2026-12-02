import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace GeneralDirection

noncomputable section

def depressed (i j x : ℝ) := x^3 - 3*i*x + j
def invI (a b c d e : ℝ) := c^2-3*b*d+12*a*e
def invJ (a b c d e : ℝ) := 72*a*c*e+9*b*c*d-27*a*d^2-27*b^2*e-2*c^3
def detGram (a b c d e s : ℝ) :=
  2*s^3-c*s^2+(b*d/2-2*a*e)*s+a*c*e-a*d^2/4-b^2*e/4

theorem det_to_depressed (a b c d e s : ℝ) :
    108*detGram a b c d e s =
      depressed (invI a b c d e) (invJ a b c d e) (6*s-c) := by
  unfold detGram depressed invI invJ
  ring

theorem det_at_wall (a b c d e : ℝ) (ha : a ≠ 0) :
    let w := c/2-b^2/(8*a)
    4*a*detGram a b c d e w = -(a*d-b*w)^2 := by
  dsimp [detGram]
  field_simp [ha]
  ring

private theorem increasing_right {r x y : ℝ} (j : ℝ) (hr : 0 ≤ r)
    (hx : r ≤ x) (hy : x ≤ y) :
    depressed (r^2) j x ≤ depressed (r^2) j y := by
  have hxy := le_trans hx hy
  have h₁ := mul_self_le_mul_self hr hx
  have h₂ := mul_self_le_mul_self hr hxy
  have h₃ := mul_le_mul hxy hx hr (le_trans hr hxy)
  have hcoef : 0 ≤ y^2+y*x+x^2-3*r^2 := by nlinarith only [h₁,h₂,h₃]
  have hprod := mul_nonneg (sub_nonneg.mpr hy) hcoef
  unfold depressed
  nlinarith only [hprod]

/-- A cubic is positive somewhere before a nonpositive wall precisely when
    its left stationary point is before that wall and has positive value. -/
theorem cubic_before_wall {i j w : ℝ} (hw : depressed i j w ≤ 0) :
    (∃ x, x < w ∧ 0 < depressed i j x) ↔
    0 < i ∧ -Real.sqrt i < w ∧ 0 < j+2*(Real.sqrt i)^3 := by
  constructor
  · rintro ⟨x, hx, hp⟩
    have hi : 0 < i := by
      by_contra hn
      have hle : i ≤ 0 := le_of_not_gt hn
      have hcoef : 0 ≤ w^2+w*x+x^2-3*i := by
        nlinarith only [hle,sq_nonneg (w+x),sq_nonneg w,sq_nonneg x]
      have hprod := mul_nonneg (sub_nonneg.mpr hx.le) hcoef
      unfold depressed at hw hp
      nlinarith only [hw,hp,hprod]
    set r := Real.sqrt i
    have hr : 0 ≤ r := Real.sqrt_nonneg _
    have hr₂ : r^2 = i := Real.sq_sqrt hi.le
    have hwall : -r < w := by
      by_contra hn
      have hw' : w ≤ -r := le_of_not_gt hn
      have h := increasing_right 0 hr (show r ≤ -w by linarith only [hw'])
        (show -w ≤ -x by linarith only [hx])
      rw [hr₂] at h
      unfold depressed at h hp hw
      linarith only [h,hp,hw]
    have hcut : x < 2*r := by
      by_contra hn
      have hle : 2*r ≤ x := le_of_not_gt hn
      have h := increasing_right j hr (show r ≤ x by linarith only [hr,hle]) hx.le
      rw [hr₂] at h
      linarith
    have hdiff : depressed i j x-(j+2*r^3) = (x+r)^2*(x-2*r) := by
      rw [←hr₂]
      unfold depressed
      ring
    have hprod := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (x+r)) (sub_nonpos.mpr hcut.le)
    exact ⟨hi,hwall,by linarith only [hp,hdiff,hprod]⟩
  · rintro ⟨hi,hw',hp⟩
    refine ⟨-Real.sqrt i,hw',?_⟩
    have he : depressed i j (-Real.sqrt i) = j+2*(Real.sqrt i)^3 := by
      calc
        _ = (-Real.sqrt i)^3-3*(Real.sqrt i)^2*(-Real.sqrt i)+j := by
          rw [Real.sq_sqrt hi.le]
          rfl
        _ = _ := by ring
    exact he.symm ▸ hp

/-- Eliminate the free Gram entry from the two strict Sylvester inequalities. -/
theorem gram_entry_elimination (a b c d e : ℝ) (ha : 0 < a) :
    (∃ s, 0 < a*(c-2*s)-b^2/4 ∧ 0 < detGram a b c d e s) ↔
    let i := invI a b c d e
    let j := invJ a b c d e
    0 < i ∧ 3*b^2-8*a*c < 4*a*Real.sqrt i ∧ 0 < j+2*(Real.sqrt i)^3 := by
  let w := c/2-b^2/(8*a)
  have ha₀ := ne_of_gt ha
  have hneg : detGram a b c d e w ≤ 0 := by
    have hz := det_at_wall a b c d e ha₀
    change 4*a*detGram a b c d e w = -(a*d-b*w)^2 at hz
    by_contra hn
    have hpos := mul_pos (show 0 < 4*a by linarith) (lt_of_not_ge hn)
    nlinarith only [hpos,hz,sq_nonneg (a*d-b*w)]
  have hwall : depressed (invI a b c d e) (invJ a b c d e) (6*w-c) ≤ 0 := by
    rw [←det_to_depressed]
    linarith
  have hlin (s : ℝ) : 0 < a*(c-2*s)-b^2/4 ↔ s < w := by
    have hid : a*(c-2*s)-b^2/4 = (2*a)*(w-s) := by
      dsimp [w]
      field_simp [ha₀]
      ring
    rw [hid, mul_pos_iff_of_pos_left (show 0 < 2*a by linarith), sub_pos]
  have htrans :
      (∃ s, 0 < a*(c-2*s)-b^2/4 ∧ 0 < detGram a b c d e s) ↔
      ∃ x, x < 6*w-c ∧ 0 < depressed (invI a b c d e) (invJ a b c d e) x := by
    constructor
    · rintro ⟨s,hs,hd⟩
      have h := (hlin s).mp hs
      refine ⟨6*s-c,by linarith only [h],?_⟩
      rw [←det_to_depressed]
      linarith
    · rintro ⟨x,hx,hp⟩
      let s := (x+c)/6
      have he : 6*s-c=x := by dsimp [s]; ring
      refine ⟨s,(hlin s).mpr (by linarith only [he,hx]),?_⟩
      have h := det_to_depressed a b c d e s
      rw [he] at h
      linarith only [hp,h]
  have hcomp (r : ℝ) : -r < 6*w-c ↔ 3*b^2-8*a*c < 4*a*r := by
    have HID : (4*a)*(6*w-c+r) = 4*a*r-(3*b^2-8*a*c) := by
      dsimp [w]
      field_simp [ha₀]
      ring
    constructor
    · intro h
      have hh := mul_pos (show 0 < 4*a by linarith) (show 0 < 6*w-c+r by linarith)
      linarith only [HID,hh]
    · intro h
      have hh : 0 < (4*a)*(6*w-c+r) := by linarith only [HID,h]
      have hsum := (mul_pos_iff_of_pos_left (show 0 < 4*a by linarith)).mp hh
      linarith
  rw [htrans,cubic_before_wall hwall,hcomp]

private theorem below_positive {x y : ℝ} (hy : 0 < y) :
    x < y ↔ x < 0 ∨ x^2 < y^2 := by
  constructor
  · intro h
    by_cases hx : x < 0
    · exact Or.inl hx
    · have hs := mul_pos (sub_pos.mpr h) (add_pos_of_pos_of_nonneg hy (le_of_not_gt hx))
      exact Or.inr (by nlinarith only [hs])
  · rintro (hx | hs)
    · exact lt_trans hx hy
    · by_contra hn
      have hxy := le_of_not_gt hn
      have hp := mul_nonneg (sub_nonneg.mpr hxy)
        (add_nonneg (le_trans hy.le hxy) hy.le)
      nlinarith only [hs,hp]

/-- A coefficient-only strict test, including quartics of zero discriminant. -/
theorem gram_entry_polynomial (a b c d e : ℝ) (ha : 0 < a) :
    (∃ s, 0 < a*(c-2*s)-b^2/4 ∧ 0 < detGram a b c d e s) ↔
    let i := invI a b c d e
    let j := invJ a b c d e
    let t := 3*b^2-8*a*c
    0<i ∧ (t<0 ∨ 0<16*a^2*i-t^2) ∧ (0<j ∨ 0<4*i^3-j^2) := by
  rw [gram_entry_elimination a b c d e ha]
  let i := invI a b c d e
  let j := invJ a b c d e
  let t := 3*b^2-8*a*c
  change (0<i ∧ t<4*a*Real.sqrt i ∧ 0<j+2*(Real.sqrt i)^3) ↔
    (0<i ∧ (t<0 ∨ 0<16*a^2*i-t^2) ∧ (0<j ∨ 0<4*i^3-j^2))
  have both (hi : 0 < i) :
      (t<4*a*Real.sqrt i ∧ 0<j+2*(Real.sqrt i)^3) ↔
      ((t<0 ∨ 0<16*a^2*i-t^2) ∧ (0<j ∨ 0<4*i^3-j^2)) := by
    have hr := Real.sqrt_pos.mpr hi
    have hs := Real.sq_sqrt hi.le
    have htsq : (4*a*Real.sqrt i)^2=16*a^2*i := by
      calc
        _ = 16*a^2*(Real.sqrt i)^2 := by ring
        _ = _ := by rw [hs]
    have hjsq : (2*(Real.sqrt i)^3)^2=4*i^3 := by
      calc
        _ = 4*((Real.sqrt i)^2)^3 := by ring
        _ = _ := by rw [hs]
    have hp₁ : 0 < 4*a*Real.sqrt i := mul_pos (by linarith) hr
    have hp₂ : 0 < 2*(Real.sqrt i)^3 := mul_pos (by norm_num) (pow_pos hr _)
    have h₁ := below_positive (x := t) hp₁
    have h₂ := below_positive (x := -j) hp₂
    have flip : (-j < 0) ↔ 0<j := by constructor <;> intro h <;> linarith only [h]
    have add : (0 < j+2*(Real.sqrt i)^3) ↔ -j<2*(Real.sqrt i)^3 := by
      constructor <;> intro h <;> linarith only [h]
    rw [htsq] at h₁
    rw [hjsq, flip, show (-j)^2=j^2 by ring] at h₂
    rw [sub_pos,sub_pos,add,h₁,h₂]
  constructor
  · rintro ⟨hi,h⟩
    exact ⟨hi,(both hi).mp h⟩
  · rintro ⟨hi,h⟩
    exact ⟨hi,(both hi).mpr h⟩

/-- At a simultaneous zero of all three quadratic Sylvester minors the
    resultant has zero first variation. -/
theorem proportional_resultant_variation {𝕜 : Type*} [Field 𝕜] {u v w du dv dw : 𝕜}
    (hu : u=0) (hv : v=0) (hw : w=0) :
    2*u*du-dv*w-v*dw=0 := by rw [hu,hv,hw]; ring

/-- No division by the tangent linear term: any nonzero real radial
    displacement reaching both determinant curves gives an angular zero. -/
theorem common_displacement {𝕜 : Type*} [Field 𝕜] {l q r c lam t : 𝕜} (ht : t ≠ 0)
    (hx : l+t*q+t^2*c = 0) (hy : lam*l+t*r+t^2*c = 0) :
    (q-r)*(lam*q-r)+(lam-1)^2*l*c = 0 := by
  have hr : t*((lam*q-r)+t*(lam-1)*c) = 0 := by
    calc
      _ = lam*(l+t*q+t^2*c)-(lam*l+t*r+t^2*c) := by ring
      _ = 0 := by rw [hx,hy]; ring
  have h₁ := (mul_eq_zero.mp hr).resolve_left ht
  have h₂ : (lam-1)*l-t*(q-r) = 0 := by
    calc
      _ = (lam*l+t*r+t^2*c)-(l+t*q+t^2*c) := by ring
      _ = 0 := by rw [hx,hy]; ring
  calc
    _ = (q-r)*((lam*q-r)+t*(lam-1)*c) + (lam-1)*c*((lam-1)*l-t*(q-r)) := by ring
    _ = 0 := by rw [h₁,h₂]; ring

/-- On a fixed projective line through the contact there is at most one
    other common point. This holds over the complex field as well. -/
theorem unique_common_displacement {𝕜 : Type*} [Field 𝕜] {l q r c lam t u : 𝕜}
    (hlam : lam ≠ 1) (haxis : l=0 → c≠0) (ht : t≠0) (hu : u≠0)
    (hxt : l+t*q+t^2*c=0) (hyt : lam*l+t*r+t^2*c=0)
    (hxu : l+u*q+u^2*c=0) (hyu : lam*l+u*r+u^2*c=0) : t=u := by
  have diff (v : 𝕜) (hx : l+v*q+v^2*c=0) (hy : lam*l+v*r+v^2*c=0) :
      (lam-1)*l-v*(q-r)=0 := by
    calc
      _ = (lam*l+v*r+v^2*c)-(l+v*q+v^2*c) := by ring
      _ = 0 := by rw [hx,hy]; ring
  have hd := diff t hxt hyt
  have he := diff u hxu hyu
  have same : (t-u)*(q-r)=0 := by
    calc
      _ = ((lam-1)*l-u*(q-r))-((lam-1)*l-t*(q-r)) := by ring
      _ = 0 := by rw [hd,he]; ring
  rcases mul_eq_zero.mp same with htue | hqr
  · exact sub_eq_zero.mp htue
  · rw [hqr,mul_zero,sub_zero] at hd
    have hl := (mul_eq_zero.mp hd).resolve_left (sub_ne_zero.mpr hlam)
    have hline (v : 𝕜) (hv : v≠0) (hx : l+v*q+v^2*c=0) : q+v*c=0 := by
      have hprod : v*(q+v*c)=0 := by
        calc
          _ = l+v*q+v^2*c := by rw [hl]; ring
          _ = 0 := hx
      exact (mul_eq_zero.mp hprod).resolve_left hv
    have hzero : (t-u)*c=0 := by
      calc
        _ = (q+t*c)-(q+u*c) := by ring
        _ = 0 := by rw [hline t ht hxt,hline u hu hxu]; ring
    exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_right (haxis hl))

/-- Resultant of the two cleared chord quadratics in their common length. -/
theorem edge_chord_resultant (c g h a b v l d : ℝ) :
    (g*c*(d*v*l)-v*l*(h*c))^2 -
      (g*c*b-a*(h*c))*(a*(d*v*l)-v*l*b) =
    c*v*l*((h*a-g*b)*(d*a-b)+(d*g-h)^2*v*l*c) := by ring

/-- The leading quadratic in the two trace-free directions is a square. -/
theorem edge_direction_square (i j x y : ℝ) :
    i^2*y*(-x-y)+j^2*x*(-x-y)+(-i-j)^2*x*y = -(i*y-j*x)^2 := by ring

/-- Homogenizing the edge parameter extracts the twelfth power at infinity. -/
theorem edge_discriminant_at_infinity (a b c d e u : ℝ) :
    4*(invI (u^4*a) (u^3*b) (u^2*c) (u*d) e)^3 -
      (invJ (u^4*a) (u^3*b) (u^2*c) (u*d) e)^2 =
    u^12*(4*(invI a b c d e)^3-(invJ a b c d e)^2) := by
  have hi : invI (u^4*a) (u^3*b) (u^2*c) (u*d) e = u^4*invI a b c d e := by
    unfold invI
    ring
  have hj : invJ (u^4*a) (u^3*b) (u^2*c) (u*d) e = u^6*invJ a b c d e := by
    unfold invJ
    ring
  rw [hi, hj]
  ring

/-- After removing the off-block column by congruence, taking away one height
    changes the determinant by a square with coefficient the pivot minor. -/
theorem secondary_schur_square (m n k u v e delta : ℝ) :
    let a := m-u^2
    let b := n-u*v
    let c := -u*e
    let d := k-v^2
    let f := -v*e
    let h := delta-e^2
    a*d*h+2*b*c*f-a*f^2-d*c^2-h*b^2 =
      (m*k-n^2-(k*u^2-2*n*u*v+m*v^2))*delta-(m*k-n^2)*e^2 := by
  dsimp
  ring

end
end GeneralDirection
