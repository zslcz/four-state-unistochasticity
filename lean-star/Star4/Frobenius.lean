import Star4.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul

open Set Filter Topology
noncomputable section
namespace Star4

def frob (R X : Table) : ℝ := ∑ i, ∑ j, R i j * X i j
def sq (X : Table) : ℝ := frob X X

lemma entry_le (X : Table) (i j : I) : X i j ^ 2 ≤ sq X := by
  rw [pow_two]
  exact le_trans (Finset.single_le_sum (f:=fun k => X i k * X i k)
    (fun _ _ => mul_self_nonneg _) (Finset.mem_univ j))
    (Finset.single_le_sum (f:=fun i => ∑ k, X i k * X i k)
    (fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (Finset.mem_univ i))

lemma sq_nonneg' (X : Table) : 0 ≤ sq X :=
  le_trans (sq_nonneg _) (entry_le X 0 0)

lemma sq_pos_sub {X Y : Table} (hne : X ≠ Y) : 0 < sq (X-Y) := by
  by_contra hn
  apply hne
  funext i j
  have he := le_trans (entry_le (X-Y) i j) (le_of_not_gt hn)
  change (X i j - Y i j)^2 ≤ 0 at he
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm he (sq_nonneg _)))

lemma continuous_sq : Continuous sq := by
  unfold sq frob
  apply continuous_finset_sum; intro i _
  apply continuous_finset_sum; intro j _
  exact (((continuous_apply j).comp (continuous_apply i))).mul
    ((continuous_apply j).comp (continuous_apply i))

lemma sq_move (R D : Table) (s : ℝ) :
    sq (R-s • D) = sq R-2*s*frob R D+s^2*sq D := by
  simp only [sq,frob,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

lemma frob_sum (R X Y : Table) : frob R (X+Y) = frob R X+frob R Y := by
  simp [frob,mul_add,Finset.sum_add_distrib]
lemma frob_sub (R X Y : Table) : frob R (X-Y) = frob R X-frob R Y := by
  simp [frob,mul_sub,Finset.sum_sub_distrib]
lemma frob_scale (R X : Table) (s : ℝ) : frob R (s • X) = s*frob R X := by
  simp only [frob,Finset.mul_sum,Pi.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  ring

/-- A proximal normal is an actual nearest-ball witness in the ambient
    real space. There is no smoothness or uniqueness condition. -/
structure Contact (B R : Table) : Prop where
  member : B ∈ feasible
  pos : Positive B
  toward : 0 < frob R (J-B)
  nearest : ∀ C ∈ feasible, sq R ≤ sq (R-(C-B))

theorem Contact.excludes {B R : Table} (h : Contact B R)
    {V : Table} (hp : 0 < frob R V) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ Ioo (0:ℝ) δ, B+s • V ∉ feasible := by
  have hd := add_pos_of_nonneg_of_pos (sq_nonneg' V) zero_lt_one
  refine ⟨frob R V/(sq V+1),div_pos hp hd,?_⟩
  intro s hs hm
  have hu := (lt_div_iff hd).mp hs.2
  have he := h.nearest _ hm
  rw [add_sub_cancel_left,sq_move] at he
  linarith only [he,mul_lt_mul_of_pos_left hu hs.1, mul_pos hs.1 hp, sq_nonneg s]

/-- Differentiability is demanded only of the feasible test path. -/
theorem Contact.tangent {B R : Table} (h : Contact B R) {C : ℝ → Table} {V : Table}
    (hc : ∀ᶠ u in 𝓝 (0:ℝ), C u ∈ feasible) (he : C 0=B)
    (hd : ∀ i j, HasDerivAt (fun u => C u i j) (V i j) 0) :
    frob R V=0 := by
  let d := fun u => R-(C u-B)
  have hz : d 0=R := by simp [d,he]
  have hmin : IsLocalMin (fun u => sq (d u)) 0 := by
    filter_upwards [hc] with u hu
    change sq (d 0) ≤ sq (d u)
    rw [hz]
    exact h.nearest _ hu
  have hh : HasDerivAt (fun u => sq (d u)) ((-2)*frob R V) 0 := by
    simp only [sq,frob,Finset.mul_sum]
    apply HasDerivAt.sum
    intro i _
    apply HasDerivAt.sum
    intro j _
    have ha : HasDerivAt (fun u => d u i j) (0-(V i j-0)) 0 :=
      (hasDerivAt_const (0:ℝ) (R i j)).sub
        ((hd i j).sub (hasDerivAt_const (0:ℝ) (B i j)))
    have ht := ha.mul ha
    rw [hz] at ht
    convert ht using 1
    ring
  linarith only [hmin.hasDerivAt_eq_zero hh]

#print axioms Contact.tangent
#print axioms Contact.excludes
end Star4
