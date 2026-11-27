import AuditAlgebra
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.LinearCombination

noncomputable section
open Set
namespace FourState

def eliminant (c l r : ℝ) := (c^2-l-r)^2-4*l*r

/-- No alignment assumption. A feasible vertical slice with nonpositive
    eliminant and an extremal slice with zero width force a common boundary. -/
theorem noAlignment {a b : ℝ} {c l r : ℝ → ℝ} (hab : a≤b)
    (hc : ContinuousOn c (Icc a b)) (hl : ContinuousOn l (Icc a b))
    (hr : ContinuousOn r (Icc a b))
    (nn : ∀ x ∈ Icc a b, 0≤l x ∧ 0≤r x)
    (start : eliminant (c a) (l a) (r a)≤0) (edge : l b=0 ∨ r b=0) :
    ∃ x ∈ Icc a b,
      c x=Real.sqrt (l x)+Real.sqrt (r x) ∨ c x=Real.sqrt (l x)-Real.sqrt (r x) ∨
      c x= -Real.sqrt (l x)+Real.sqrt (r x) ∨ c x= -Real.sqrt (l x)-Real.sqrt (r x) := by
  let f := fun x => eliminant (c x) (l x) (r x)
  have hf : ContinuousOn f (Icc a b) :=
    ((((hc.pow 2).sub hl).sub hr).pow 2).sub ((continuousOn_const.mul hl).mul hr)
  have right : 0≤f b := by
    dsimp [f,eliminant]; rcases edge with e|e <;> rw [e] <;> simp [sq_nonneg]
  obtain ⟨x,hx,hf0⟩ := intermediate_value_Icc hab hf (show 0 ∈ Icc (f a) (f b) from ⟨start,right⟩)
  refine ⟨x,hx,(signedBranches _ _ _).mp ?_⟩
  rw [Real.sq_sqrt (nn x hx).1,Real.sq_sqrt (nn x hx).2]
  exact hf0

/-- Once the universal two first-order cancellations are established, this
    polynomial identity justifies removing the fourth power at the flat table. -/
theorem divideFourth (t c l r e : ℝ) (h : l-r=t^2*e) :
    -eliminant (t^2*c) l r =
      t^4*(2*c^2*(l+r)-t^4*c^4-e^2) := by
  unfold eliminant
  linear_combination -(l-r+t^2*e)*h

theorem gramFirstOrder (u v w z x dx : ℝ) (hs : u+v+w+z=0) :
    x^2*(-2*(u-v+w-z)+4*(u+w))=0 ∧
    (dx+2*x*(u+v))+(dx+2*x*(w+z)) =
       (dx-2*x*(u+v))+(dx-2*x*(w+z)) := by
  constructor
  · linear_combination 2*x^2*hs
  · linear_combination 4*x*hs

#print axioms noAlignment
#print axioms divideFourth
#print axioms gramFirstOrder
end FourState
