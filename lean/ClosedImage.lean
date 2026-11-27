import MixedSymmetry
import GlobalReduction
import Mathlib.Analysis.Complex.Basic

noncomputable section
open Set ComplexConjugate
namespace FourState
abbrev Amplitudes := Fin 4 → Vec
def orthSet : Set Amplitudes :=
  {u | ∀ j k, dot (u j) (u k) = if j=k then 1 else 0}
def moduli (u : Amplitudes) : Table := fun i j => Complex.normSq (u j i)

private theorem entryCont (j i : Fin 4) : Continuous (fun u : Amplitudes => u j i) :=
  (continuous_apply i).comp (continuous_apply j)

private theorem compactOrth : IsCompact orthSet := by
  have closed : IsClosed orthSet := by
    unfold orthSet
    simp only [setOf_forall]
    apply isClosed_iInter; intro j
    apply isClosed_iInter; intro k
    apply isClosed_eq _ continuous_const
    let c := fun i => (entryCont j i).mul (Complex.continuous_conj.comp (entryCont k i))
    exact (((c 0).add (c 1)).add (c 2)).add (c 3)
  apply (isCompact_closedBall (0 : Amplitudes) 1).of_isClosed_subset closed
  intro u hu
  rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
  intro j
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  have h := congrArg Complex.re (hu j j)
  simp only [dot,if_pos rfl,if_true,Complex.mul_conj,Complex.add_re,Complex.ofReal_re,Complex.one_re] at h
  have le : Complex.normSq (u j i) ≤ 1 := by
    have indices : ∀ k : Fin 4, k=0 ∨ k=1 ∨ k=2 ∨ k=3 := by decide
    rcases indices i with e|e|e|e <;> rw [e] <;>
      linarith only [h,Complex.normSq_nonneg (u j 0),Complex.normSq_nonneg (u j 1),
        Complex.normSq_nonneg (u j 2),Complex.normSq_nonneg (u j 3)]
  rw [Complex.norm_eq_abs]
  nlinarith only [le,Complex.sq_abs (u j i),sq_nonneg (Complex.abs (u j i)-1)]

/-- Closedness of the actual set of four-column complex-unitary probability tables. -/
theorem closedUnistochastic : IsClosed {b : Table | Unistochastic b} := by
  have he : {b : Table | Unistochastic b} = moduli '' orthSet := by
    ext b; constructor
    · rintro ⟨u,hu,hb⟩
      exact ⟨u,hu,funext (fun i => funext (fun j => hb i j))⟩
    · rintro ⟨u,hu,rfl⟩
      exact ⟨u,hu,fun _ _ => rfl⟩
  rw [he]
  apply (compactOrth.image _).isClosed
  exact continuous_pi (fun i => continuous_pi (fun j => Complex.continuous_normSq.comp (entryCont j i)))

/-- It suffices to test any dense family of endpoint/time pairs for which the
    endpoint table and the time depend continuously on the parameters. -/
theorem denseMixTest {X : Type*} [TopologicalSpace X] {d : Set X}
    {b : X → Table} {t : X → ℝ} (hd : Dense d) (hb : Continuous b) (ht : Continuous t) :
    (∀ x, Unistochastic (fun i j => mix (t x) (b x i j))) ↔
    (∀ x ∈ d, Unistochastic (fun i j => mix (t x) (b x i j))) := by
  apply denseClosedTest hd closedUnistochastic
  apply continuous_pi; intro i
  apply continuous_pi; intro j
  exact ((continuous_const.sub ht).div_const 4).add
      (ht.mul ((continuous_apply j).comp ((continuous_apply i).comp hb)))

#print axioms closedUnistochastic
#print axioms denseMixTest
end FourState
