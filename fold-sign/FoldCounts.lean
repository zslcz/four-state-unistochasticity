import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace FoldCounts

/-- The signatures here have already been identified by the real-root decomposition. -/
theorem closed_twice (i o e : ℤ) :
    (i+o+e) + (i-o) + e = 2*(i+e) := by ring

theorem detects_closed {i o e : ℤ} (hi : 0 ≤ i) (he : 0 ≤ e) :
    0 < (i+o+e) + (i-o) ↔ 0 < i+e := by omega

/-- A degree bound and the two zeros (with multiplicity) between successive
positive components imply the uniform bound. The root-separation argument is in the paper. -/
theorem nineteen {k d : ℕ} (hd : d ≤ 36) (hsep : 2*k ≤ d+2) : k ≤ 19 := by omega

theorem edge_triangle (a b c d t e : ℝ) :
    let P := (a+t+e)*(b+t-e)
    let Q := (a-t-e)*(b-t+e)
    4*P*Q-(P+Q-c*d)^2 =
      4*c*d*(a*b+t^2-e^2)-(2*(a+b)*t+2*(b-a)*e)^2-(c*d)^2 := by
  dsimp
  ring

end FoldCounts
