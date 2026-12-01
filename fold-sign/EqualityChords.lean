import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Instances.Real
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FunProp
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul

namespace EqualityChords

noncomputable section

def summand (w x y z : ℝ) : ℝ :=
  w * (1+x)*(1+y)*(1+z) - (1-w)*(1-x)*(1-y)*(1-z)

theorem walsh_numerator (a b c x y z : ℝ) :
    summand a x y z + summand b x (-y) (-z) +
    summand c (-x) y (-z) + summand (2-a-b-c) (-x) (-y) z =
    4*(x*y*z + (a+b-1)*y*z + (a+c-1)*x*z + (1-b-c)*x*y) := by
  unfold summand
  ring

/-- Resultant of two binary quadratics given by their coefficients. -/
def res2 (a b c d e f : ℝ) : ℝ :=
  (a*f-c*d)^2 - (a*e-b*d)*(b*f-c*e)

theorem quadratic_resultant_discriminants (a b c d e f : ℝ) :
    4 * res2 a b c d e f =
      (b*e-2*a*f-2*c*d)^2 - (b^2-4*a*c)*(e^2-4*d*f) := by
  unfold res2
  ring

/-- Four times the discriminant in the phase coordinate is the product of the
    two triangle polynomials in the squared diagonal coordinate. -/
theorem gram_projection_discriminant (l₁ l₂ l₃ l₄ x : ℝ) :
    let z := (x-l₁-l₂)/2
    let w := (l₄-l₃-x)/2
    4*((2*(z+l₁)*w)^2 + 4*x*(l₁*l₂*l₃-l₁*w^2-l₃*z^2)) =
      (4*l₁*l₂-(x-l₁-l₂)^2)*(4*l₃*l₄-(x-l₃-l₄)^2) := by
  dsimp
  ring

theorem residual_at_endpoint (a b c d e f x ξ q : ℝ)
    (hdisc : (b^2-4*a*c)*(e^2-4*d*f) = 0)
    (hfactor : res2 a b c d e f = (x-ξ)^2*q) :
    (2*(x-ξ))^2*q = (b*e-2*a*f-2*c*d)^2 := by
  have h := quadratic_resultant_discriminants a b c d e f
  rw [hdisc, sub_zero, hfactor] at h
  calc
    _ = 4*((x-ξ)^2*q) := by ring
    _ = _ := h

theorem antipodal_resultant (a b c d h k s : ℝ) :
    res2 (-a) (-a*s+b*(k^2-h^2)) (-b*h^2*s)
         (-c) (-c*s+d*(k^2-h^2)) (-d*h^2*s) =
    h^2*k^2*s^2*(a*d-b*c)^2 := by
  unfold res2
  ring

theorem gamma_discriminant (A B C E P Q : ℝ) :
    ((E-C)*(A+B)-Q^2+P^2)^2 -
      4*(E-C)*((E-C)*A*B-Q^2*A+P^2*B) =
    ((E-C)*(B-A)-(P+Q)^2)*((E-C)*(B-A)-(P-Q)^2) := by
  ring

end
end EqualityChords

namespace EqualityChords

/-- Elimination of the common positive radius in a traceless diagonal direction. -/
theorem direction_quartic (l q r c a t : ℝ) (hl : l ≠ 0)
    (hx : l + t*q + t^2*c = 0) (hy : a*l + t*r + t^2*c = 0) :
    (q-r)*(a*q-r)+(a-1)^2*l*c = 0 := by
  have hrel : (a-1)*l-t*(q-r) = 0 := by
    calc
      _ = (a*l+t*r+t^2*c)-(l+t*q+t^2*c) := by ring
      _ = 0 := by rw [hx, hy]; ring
  have hmul : l*((q-r)*(a*q-r)+(a-1)^2*l*c) = 0 := by
    calc
      _ = (q-r)^2*(l+t*q+t^2*c) +
          ((a-1)*l-t*(q-r))*(q*(q-r)+c*((a-1)*l+t*(q-r))) := by ring
      _ = 0 := by rw [hx, hrel]; ring
  exact (mul_eq_zero.mp hmul).resolve_left hl

/-- At a zero of the direction determinant this identity distinguishes the two roots. -/
theorem direction_square (h q l c : ℝ) :
    (2*h+q)^2-(q^2-4*l*c) = 4*(h*(h+q)+l*c) := by ring

/-- If the signed test starts negative, any quartic zero at the far end
    brackets a selected zero along the path. -/
theorem negative_reference {D p f : ℝ → ℝ}
    (hc : ContinuousOn (fun t => Real.sqrt (D t)-p t) (Set.Icc (0 : ℝ) 1))
    (h₀ : Real.sqrt (D 0)-p 0 < 0) (h₁ : f 1 = 0)
    (hs : 4*f 1=(p 1)^2-D 1) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, Real.sqrt (D t)-p t = 0 := by
  have hD : D 1 = (p 1)^2 := by linarith only [hs,h₁]
  apply intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1) hc
  refine ⟨le_of_lt h₀, ?_⟩
  change 0 ≤ Real.sqrt (D 1)-p 1
  rw [hD, Real.sqrt_sq_eq_abs]
  exact sub_nonneg.mpr (le_abs_self _)

/-- Clearing the positive factor g h² in the direction quartic. -/
theorem cleared_direction_quartic (g h a b c volume ell detN : ℝ)
    (hg : g ≠ 0) (hh : h ≠ 0) :
    g*h^2*((a/g-b/h)*(c*g/h*(a/g)-b/h) +
      (c*g/h-1)^2*(volume/g)*ell*detN) =
    (h*a-g*b)*(c*a-b)+(c*g-h)^2*volume*ell*detN := by
  field_simp [hg,hh]
  ring

/-- On a real affine direction chart, a selector zero cannot be a simple
    quartic root when the first chord discriminant is nonnegative. -/
theorem selector_zero_multiple {p f : ℝ → ℝ} {a dp df : ℝ}
    (hp : HasDerivAt p dp a) (hf : HasDerivAt f df a)
    (hn : ∀ t, 0 ≤ p t * p t - 4 * f t) (hp₀ : p a = 0) (hf₀ : f a = 0) :
    df = 0 := by
  let D := fun t => p t * p t - 4 * f t
  have hm : IsLocalMin D a := by
    apply Filter.eventually_of_forall
    intro t
    simpa [D, hp₀, hf₀] using hn t
  have hd := (hp.mul hp).sub (hf.const_mul 4)
  have he := hm.hasDerivAt_eq_zero hd
  rw [hp₀] at he
  linarith

theorem selector_gap (h q a : ℝ) :
    2*a*h + (q-(a-1)*h) - (2*h+q) = (a-1)*h := by ring

theorem complement_cofactor (b e i j k : ℝ) :
    ((b+j^2)*(e+k^2)-(j*k-i)^2) -
    ((b+j^2)*(e+k^2)-(j*k+i)^2) = 4*i*j*k := by ring

def residualLoss (y : ℝ) : ℝ := 12178240*y^2-1795536*y+14637

theorem two_surviving_projections :
    (∃ y ∈ Set.Icc (0 : ℝ) (1/100), residualLoss y = 0) ∧
    (∃ y ∈ Set.Icc (13/100 : ℝ) (14/100), residualLoss y = 0) := by
  have hc : Continuous residualLoss := by unfold residualLoss; fun_prop
  constructor
  · exact intermediate_value_Icc' (by norm_num : (0:ℝ) ≤ 1/100) hc.continuousOn
      (show 0 ∈ Set.Icc (residualLoss (1/100)) (residualLoss 0) from by
        constructor <;> norm_num [residualLoss])
  · exact intermediate_value_Icc (by norm_num : (13/100:ℝ) ≤ 14/100) hc.continuousOn
      (show 0 ∈ Set.Icc (residualLoss (13/100)) (residualLoss (14/100)) from by
        constructor <;> norm_num [residualLoss])

theorem regular_loss_ratio :
    (-70805/1318877248 : ℝ) / (-73185/42716672) = 952/30381 ∧
    (952/30381 : ℝ) > 0 := by norm_num

end EqualityChords
