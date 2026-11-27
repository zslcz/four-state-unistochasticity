import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section

namespace FourState

def mix (t x : ℝ) := (1-t)/4+t*x
def S3Region (b d : ℝ) : Prop :=
  (b+3*d)^2 ≤ 4*d ∨ b ≤ d ∧ 3*(b+3*d) ≤ 4

theorem s3RegionStar {t b d : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1)
    (h : S3Region b d) : S3Region (mix t b) (mix t d) := by
  rcases h with h | ⟨hb,hd⟩
  · left
    have id : 4*mix t d-(mix t b+3*mix t d)^2 =
        t*(4*d-(b+3*d)^2)+t*(1-t)*(b+3*d-1)^2 := by unfold mix; ring
    rw [← sub_nonneg, id]
    exact add_nonneg (mul_nonneg h0 (sub_nonneg.mpr h))
      (mul_nonneg (mul_nonneg h0 (sub_nonneg.mpr h1)) (sq_nonneg _))
  · right
    constructor
    · unfold mix; linarith [mul_le_mul_of_nonneg_left hb h0]
    · unfold mix; nlinarith [mul_nonneg h0 (sub_nonneg.mpr hd)]

def tri (x p q : ℝ) := 4*x*p-(x+p-q)^2

theorem s3Elimination (b d x : ℝ) :
    let a := 1-3*b
    let c := 1-b-2*d
    let y := x+(d-b)^2
    (4*b*d-x)*tri x (a*b) (b*c)*y-(4*c*d-y)*tri y (b*b) (d*d)*x =
      4*(d-b)*(4*b*d-x)*(x-b*(d-b))*(b*(d-b)^2-(1-2*b-2*d)*x) := by
  dsimp [tri]; ring

theorem singleElimination (s w p q m k y : ℝ) :
    let a := (s-p-q+m)/2
    let b := (s+p-q-m)/2
    let c := (s-p+q-m)/2
    let d := (s+p+q+m)/2
    let x := y-p^2
    y*tri x (a*b) (c*d) =
      (s^2-y)*(y-p^2)*(y-q^2)-(m*y-s*p*q)^2 ∧
    (w^2-y)*(y*tri x (a*b) (c*d)-x*(s^2-k^2-y)*(y-q^2)) =
      (w^2-y)*(k^2*(y-p^2)*(y-q^2)-(m*y-s*p*q)^2) := by
  dsimp [tri]; constructor <;> ring

/-- The decisive inequality when the extra upper endpoint is active. -/
theorem upperSign {s w k x y : ℝ} (hs : 0 < s) (hw : 0 ≤ w) (hws : w ≤ s)
    (hk : 0 ≤ k) (hk2 : k^2=s^2-w^2) (hx : 0 ≤ x) (hxy : x ≤ y)
    (active : s*x ≤ k*y) :
    (2*s-w)*x*y ≤ k*(x^2+y^2) := by
  have hks : k ≤ s := by nlinarith [sq_nonneg w]
  have hy : 0 ≤ y := hx.trans hxy
  have hsy : k*x ≤ s*y := (mul_le_mul_of_nonneg_right hks hx).trans
    (mul_le_mul_of_nonneg_left hxy (le_of_lt hs))
  have hfac := mul_nonneg (sub_nonneg.mpr active) (sub_nonneg.mpr hsy)
  have hww := mul_nonneg (mul_nonneg hw (sub_nonneg.mpr hws)) (mul_nonneg hx hy)
  have eq : s*(k*(x^2+y^2)-(2*s-w)*x*y) =
      (k*y-s*x)*(s*y-k*x)+(w*(s-w))*(x*y) := by
    nlinarith only [congrArg (fun z : ℝ => z*(x*y)) hk2]
  have hz : 0 ≤ s*(k*(x^2+y^2)-(2*s-w)*x*y) := by
    rw [eq]; exact add_nonneg hfac hww
  exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left hs).mp hz)

/-- Remove both square-root signs without admitting spurious sign branches. -/
theorem signedBranches (d r s : ℝ) :
    (d^2-r^2-s^2)^2-4*r^2*s^2=0 ↔
    d=r+s ∨ d=r-s ∨ d= -r+s ∨ d= -r-s := by
  have hf : (d^2-r^2-s^2)^2-4*r^2*s^2 =
    (d-(r+s))*((d-(r-s))*((d-(-r+s))*(d-(-r-s)))) := by ring
  rw [hf]
  simp only [mul_eq_zero, sub_eq_zero]

/-- The central interpolation coefficient, written for arbitrary real entries. -/
theorem gramDiagonal (t a b : ℝ) :
    mix t a * mix t b = (1-t)^2/16+t*(1-t)*(a+b)/4+t^2*a*b := by
  unfold mix; ring

theorem gramDifference (t a b c d u v w z : ℝ)
    (hi : a+b+c+d=1) (hj : u+v+w+z=1) :
    (mix t a*mix t u+mix t b*mix t v-mix t c*mix t w-mix t d*mix t z)/2 =
    t*(1-t)*(a+b+u+v-1)/4+t^2*(a*u+b*v-c*w-d*z)/2 := by
  unfold mix
  rw [show d=1-a-b-c by linarith, show z=1-u-v-w by linarith]
  ring

#print axioms s3RegionStar
#print axioms s3Elimination
#print axioms singleElimination
#print axioms upperSign
#print axioms signedBranches
#print axioms gramDiagonal
#print axioms gramDifference
end FourState
