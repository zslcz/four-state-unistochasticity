import ClosedImage

open Set
namespace FourState.PhaseCount

theorem transversalProduct (a b c d e f g h i : ℝ) :
    (a*e*i)*(a*f*h)*(b*d*i)*(b*f*g)*(c*d*h)*(c*e*g) =
    (a*b*c*d*e*f*g*h*i)^2 := by ring

/-- At J each diagonal entry of the adjugate is the sum of the two
    off-diagonal entries in the same row. Other rows follow by relabeling. -/
theorem flatAdjugateRow (L u v w : ℝ) (h : u+v+w = -L) :
    (v*w-L*u)+(u*w-L*v) = L^2-w^2 := by
  calc
    _ = (u+v)*(w-L) := by ring
    _ = (-L-w)*(w-L) := by rw [show u+v = -L-w by linarith]
    _ = _ := by ring

def resultant2 (a b c d e f : ℝ) := (a*f-c*d)^2-(a*e-b*d)*(b*f-c*e)

/-- Subtracting the first quadratic from the second leaves its resultant
    unchanged. A second-order perturbation gives a fourth-power factor. -/
theorem fourthPowerResultant (a b c d e f t : ℝ) :
    resultant2 a b c (a+t^2*d) (b+t^2*e) (c+t^2*f) =
    t^4 * resultant2 a b c d e f := by unfold resultant2; ring

/-- After translating a shared y-root to zero, this is the linear term of
    the resultant. The coefficients of either quadratic may vary separately. -/
theorem resultantLinearTerm (a b c d e f t : ℝ) :
    resultant2 a b (t*c) d e (t*f) =
    t * (-(a*e-b*d)*(b*f-c*e)) + t^2*(a*f-c*d)^2 := by unfold resultant2; ring

theorem normalRatio (x u g k A C : ℝ) (hx : x ≠ 0) (hg : g ≠ 0) (hA : A ≠ 0) :
    (x*k-u*g)*(k*A-g*C) = x*A*g^2*(k/g-u/x)*(k/g-C/A) := by
  field_simp
  ring

/-- The local factor multiplying x-r keeps its sign at a simple root.
    Nonnegative endpoint values force both endpoint differences to have the same weak sign. -/
theorem endpointNoCross (c₁ c₂ e₁ e₂ r₁ r₂ : ℝ)
    (hc : 0 < c₁*c₂) (h₁ : 0 ≤ c₁*(e₁-r₁)) (h₂ : 0 ≤ c₂*(e₂-r₂)) :
    0 ≤ (e₁-r₁)*(e₂-r₂) := by
  have h : 0 ≤ (c₁*c₂)*((e₁-r₁)*(e₂-r₂)) := by
    rw [mul_mul_mul_comm]; exact mul_nonneg h₁ h₂
  by_contra! hn
  exact (not_lt_of_ge h) (mul_neg_of_pos_of_neg hc hn)

/-- If the remaining quartic is negative at the double root, distinct roots
    on both sides remain in the physical interval. Only continuity is needed. -/
theorem twoResidualRoots (q : ℝ → ℝ) (hq : Continuous q) (a z b : ℝ)
    (haz : a < z) (hzb : z < b) (ha : 0 < q a) (hz : q z < 0) (hb : 0 < q b) :
    ∃ u ∈ Ioo a z, ∃ v ∈ Ioo z b, q u = 0 ∧ q v = 0 := by
  obtain ⟨u, hu, hqu⟩ := intermediate_value_Icc' haz.le hq.continuousOn
    (show 0 ∈ Icc (q z) (q a) from ⟨hz.le, ha.le⟩)
  obtain ⟨v, hv, hqv⟩ := intermediate_value_Icc hzb.le hq.continuousOn
    (show 0 ∈ Icc (q z) (q b) from ⟨hz.le, hb.le⟩)
  refine ⟨u, ⟨lt_of_le_of_ne hu.1 ?_, lt_of_le_of_ne hu.2 ?_⟩,
          v, ⟨lt_of_le_of_ne hv.1 ?_, lt_of_le_of_ne hv.2 ?_⟩, hqu, hqv⟩ <;>
    rintro rfl <;> linarith

/-- The real roots in a cluster have fixed parity on both sides, including
    at an endpoint when its nonzero signs agree on the regular sides. -/
theorem clusterBound (m left right : ℕ) (hl : left ≤ m) (hr : right ≤ m)
    (hp : left % 2 = right % 2) :
    left ≤ right + 2*(m/2) ∧ right ≤ left + 2*(m/2) := by omega

theorem reentryVariation (k n before after : ℕ)
    (hlose : k ≤ 2*before) (hreturn : n ≤ 2*after) (hpos : 2 ≤ n) :
    k/2 + 1 ≤ before + after := by omega

/-- Product rule at a simple discriminant crossing, for a monic quadratic
    factor with discriminant 4*v, residual discriminant d, and resultant r. -/
theorem discriminantSlope {v d r : ℝ → ℝ} {s v' d' r' : ℝ}
    (hv : HasDerivAt v v' s) (hd : HasDerivAt d d' s) (hr : HasDerivAt r r' s)
    (zero : v s = 0) :
    HasDerivAt (fun t => 4 * v t * d t * (r t)^2) (4 * v' * d s * (r s)^2) s := by
  convert (((hv.const_mul 4).mul hd).mul (hr.pow 2)) using 1
  simp [zero]

theorem lastFoldSign (radial residual disc slope : ℝ) (hq : 0 < residual)
    (hd : disc ≠ 0) (hs : slope = -4 * radial * residual^3 * disc) :
    0 < slope*disc ↔ radial < 0 := by
  have id : slope*disc = (-radial)*(4*residual^3*disc^2) := by rw [hs]; ring
  have pos : 0 < 4*residual^3*disc^2 :=
    mul_pos (mul_pos (by norm_num) (pow_pos hq 3)) (sq_pos_of_ne_zero hd)
  rw [id, mul_pos_iff_of_pos_right pos, neg_pos]

#print axioms transversalProduct
#print axioms flatAdjugateRow
#print axioms fourthPowerResultant
#print axioms resultantLinearTerm
#print axioms normalRatio
#print axioms endpointNoCross
#print axioms twoResidualRoots
#print axioms clusterBound
#print axioms reentryVariation
#print axioms discriminantSlope
#print axioms lastFoldSign
end FourState.PhaseCount
