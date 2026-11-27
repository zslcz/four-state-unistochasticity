import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace FoldNotation

noncomputable section

def triangle (x a b : ℝ) : ℝ := 4*x*a - (x+a-b)^2

def gramDet (a b c d x y : ℝ) : ℝ :=
  let z := (x-a-b)/2
  let w := (d-a-b-c)/2-z-y
  a*b*c + 2*z*y*w - a*w^2 - b*y^2 - c*z^2

def gramSlope (a b c d x y : ℝ) : ℝ :=
  let z := (x-a-b)/2
  let w := (d-a-b-c)/2-z-y
  2*((z+a)*w-(z+b)*y)

theorem slope_discriminant (a b c d x y : ℝ) :
    4*(gramSlope a b c d x y)^2 + 16*x*gramDet a b c d x y =
    triangle x a b * triangle x c d := by
  unfold gramSlope gramDet triangle
  ring

theorem signed_ratio (x u g k S R m : ℝ) (hx : x ≠ 0) (hu : u ≠ 0) (hg : g ≠ 0)
    (hS : S = 4*g^2) (hR : R = 4*k^2) (hm : m = x*k-u*g) :
    k/g = (x^2*R+u^2*S-4*m^2)/(2*x*u*S) := by
  subst S
  subst R
  subst m
  field_simp [hx, hu, hg]
  ring

theorem slope_offset (x u p q e : ℝ) :
    2*(x*(-q/2-2*u*e)-u*(-p/2)) = -(-u*p+x*q+4*x*u*e) := by ring

end
end FoldNotation
