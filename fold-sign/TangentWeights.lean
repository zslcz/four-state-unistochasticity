import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

namespace TangentWeights

noncomputable section

structure Four where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

def dx (r : Four) := (r.a-r.c)*(r.b-r.d)
def dy (r : Four) := 2*(r.a-r.b)*(r.c-r.d)

/-- Four times the energy of an edge perturbation whose four row sums vanish. -/
def balanced (r : Four) (u v : ℝ) : ℝ :=
  u*((r.a-r.b)^2+(r.c-r.d)^2) + v*((r.a-r.c)^2+(r.b-r.d)^2) -
  (u+v)*((r.a-r.d)^2+(r.b-r.c)^2)

theorem balanced_formula (r : Four) (u v : ℝ) :
    balanced r u v = -2*u*dx r-v*dy r := by
  unfold balanced dx dy
  ring

theorem tangent_cancellation (r s : Four) (u v : ℝ)
    (h : dy s * dx r = dy r * dx s) :
    dy s * balanced r u v - dy r * balanced s u v = 0 := by
  rw [balanced_formula, balanced_formula]
  calc
    _ = (-2*u)*(dy s*dx r - dy r*dx s) := by ring
    _ = 0 := by rw [h]; ring

def weight (i j : ℝ) := (i+j)/2 - 1/3

def rowEnergy (r w : Four) : ℝ :=
  (weight w.a w.b*(r.a-r.b)^2 + weight w.a w.c*(r.a-r.c)^2 +
   weight w.a w.d*(r.a-r.d)^2 + weight w.b w.c*(r.b-r.c)^2 +
   weight w.b w.d*(r.b-r.d)^2 + weight w.c w.d*(r.c-r.d)^2)/4

theorem centered_row_formula (r w : Four)
    (hr : r.d = -(r.a+r.b+r.c)) (hw : w.d = 2-w.a-w.b-w.c) :
    2*rowEnergy r w = (w.a-1/6)*r.a^2 + (w.b-1/6)*r.b^2 +
                      (w.c-1/6)*r.c^2 + (w.d-1/6)*r.d^2 := by
  unfold rowEnergy weight
  rw [hr, hw]
  ring

/-- Diagonal minor for two Bloch vectors with pair mass 1+d and mass difference a. -/
theorem pair_minor (E d a : ℝ) :
    4*E*((1+d+a)/2)^2 - (E+a*(1+d))^2 =
      ((1+d)^2-E)*(E-a^2) := by ring

/-- Complementary Bloch blocks have equal mixed projected minors. -/
theorem mixed_pair_minor_difference (E d a b : ℝ) :
    -E*(a+b)/2 +
      ((E+a*(1+d))*(E+b*(1-d))-(E-a*(1-d))*(E-b*(1+d)))/4 = 0 := by
  ring

/-- After cancellation of the mixed minor, with the reciprocal ratio cleared. -/
theorem reciprocal_pair_factors (r s k U V A B mixed : ℝ) :
    k*(r^2*U*A + 2*r*s*mixed + s^2*V*B) -
      (k^2*r^2*V*A + 2*k*r*s*mixed + s^2*U*B) =
      (U-k*V)*(k*r^2*A-s^2*B) := by ring

#print axioms tangent_cancellation
#print axioms centered_row_formula
end
end TangentWeights
