import GeneralSigns

noncomputable section
open Set
namespace FourState

/-- A closed membership test can be made on any dense set of parameter pairs.
    The application uses the product of Cayley parameters and the mixing interval. -/
theorem denseClosedTest {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {d : Set X} {s : Set Y} {f : X → Y} (hd : Dense d) (hs : IsClosed s)
    (hf : Continuous f) :
    (∀ x, f x ∈ s) ↔ (∀ x ∈ d, f x ∈ s) := by
  refine ⟨fun h x _ => h x, ?_⟩
  intro h x
  exact closure_minimal (show d ⊆ f ⁻¹' s from h) (hs.preimage hf) (hd x)

/-- Sum of the two real row-rotation accelerations for each partner row.
    The four variables form one probability column. -/
theorem traceRow (a b c d : ℝ) (sumCol : a+b+c+d=1) :
    4*(b-a)+4*(c-a)+4*(d-a) = -16*(a-1/4) := by
  linarith

/-- Sign criterion at a fold whose outward second variation is strictly negative. -/
theorem foldSign (p q h : ℝ) (ht : h = -16*p) (hq : q < 0) :
    0 ≤ p ↔ 0 ≤ h*q := by
  rw [ht]
  constructor
  · intro hp
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) hq.le
  · intro hh
    by_contra! hp
    exact (not_lt_of_ge hh) (mul_neg_of_pos_of_neg (by linarith) hq)

#print axioms denseClosedTest
#print axioms traceRow
#print axioms foldSign
end FourState
