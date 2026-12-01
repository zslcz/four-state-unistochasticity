import Mathlib.Topology.Instances.Real
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace PairedChords

noncomputable section

/-- Triangle test for the first Gram block. The second uses c ↦ -c. -/
def tri (a b c y z v e s : ℝ) : ℝ :=
  let m := 1-y-z+a^2
  let i := a*b+c
  let j := a*c+b
  let k := b*c+a
  let l := y+b^2
  let n := z+c^2
  let co := l*n-k^2
  let det := m*co-i^2*n-j^2*l+2*i*j*k
  let gap := n-2*v*k+v^2*l
  (1+e*v)^2*(det+co*s)-s*((m+s)*gap-(j-v*i)^2)

set_option maxHeartbeats 2000000 in
theorem upper_plus (a b c y z v : ℝ) :
    tri a b c y z v 1 (y+z+2*a) =
    -(v*((1+a)*(y+a)+b^2-c^2)-((1+a)*(z+a)-b^2+c^2))^2 := by
  unfold tri
  ring

set_option maxHeartbeats 2000000 in
theorem upper_minus (a b c y z v : ℝ) :
    tri a b c y z v (-1) (y+z-2*a) =
    -(v*((1-a)*(y-a)+b^2-c^2)+((1-a)*(z-a)-b^2+c^2))^2 := by
  unfold tri
  ring

theorem schur_elimination (k x y p q s : ℝ) :
    x*(k*q-s*y)-y*(k*p-s*x)=k*(x*q-y*p) := by ring

/-- Bracketing includes a zero at either endpoint. -/
theorem closed_interval_root {a b : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b))
    (h : (0 ≤ f a ∧ f b ≤ 0) ∨ (f a ≤ 0 ∧ 0 ≤ f b)) :
    ∃ s ∈ Set.Icc a b, f s = 0 := by
  rcases h with h | h
  · exact intermediate_value_Icc' hab hf ⟨h.2,h.1⟩
  · exact intermediate_value_Icc hab hf ⟨h.1,h.2⟩

theorem endpoint_factor_root {a b k p q : ℝ} {f : ℝ → ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Set.Icc a b))
    (ha : f a = k*p) (hb : f b = k*q) (hp : 0 ≤ p) (hq : q ≤ 0) :
    ∃ s ∈ Set.Icc a b, f s = 0 := by
  apply closed_interval_root hab hf
  rw [ha, hb]
  rcases le_total 0 k with hk | hk
  · exact Or.inl ⟨mul_nonneg hk hp, mul_nonpos_of_nonneg_of_nonpos hk hq⟩
  · exact Or.inr ⟨mul_nonpos_of_nonpos_of_nonneg hk hp, mul_nonneg_of_nonpos_of_nonpos hk hq⟩

def exampleQuartic (v : ℝ) :=
  -7*(20*v-1)^2*(74075*v^2+66655*v-432)/3725000000

theorem effective_double_factor :
    ∃ R : ℝ → ℝ, (∀ v, exampleQuartic v = (v-1/20)^2*R v) ∧
        R (1/20) ≠ 0 ∧ (1399/238400 : ℝ) > 0 ∧ (399/47680 : ℝ) > 0 := by
  refine ⟨fun v => -7*400*(74075*v^2+66655*v-432)/3725000000, ?_, ?_⟩
  · intro v
    unfold exampleQuartic
    ring
  · norm_num

end
end PairedChords
