import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
open ComplexConjugate Set Filter Topology

noncomputable section
namespace Star4
abbrev I := Fin 4
abbrev Table := I → I → ℝ
abbrev Amp := I → I → ℂ

/-- Rows first. The columns of the square complex array are orthonormal. -/
def Ortho (U : Amp) : Prop :=
  ∀ j k, ∑ i, U i j * conj (U i k) = if j = k then 1 else 0
def born (U : Amp) : Table := fun i j => Complex.normSq (U i j)
def feasible : Set Table := born '' {U | Ortho U}
def J : Table := fun _ _ => 1/4
def ray (B : Table) (t : ℝ) : Table := J + t • (B-J)
def Positive (B : Table) : Prop := ∀ i j, 0 < B i j
def Star : Prop := ∀ B ∈ feasible, ∀ t ∈ Icc (0:ℝ) 1, ray B t ∈ feasible

/-- The target is written out without auxiliary geometric predicates. -/
def UnitaryTarget : Prop := ∀ U : Amp, Ortho U → ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
  ∃ V : Amp, Ortho V ∧ ∀ i j, Complex.normSq (V i j) =
    (1-t)/4+t*Complex.normSq (U i j)

lemma ray_entry (B : Table) (t : ℝ) (i j : I) :
    ray B t i j = (1-t)/4+t*B i j := by
  change 1/4 + t*(B i j - 1/4) = _
  ring

theorem target_iff : UnitaryTarget ↔ Star := by
  constructor
  · rintro h _ ⟨U,hu,rfl⟩ t ht
    obtain ⟨V,hv,e⟩ := h U hu t ht.1 ht.2
    exact ⟨V,hv,funext fun i => funext fun j => (e i j).trans (ray_entry (born U) t i j).symm⟩
  · intro h U hu t h0 h1
    obtain ⟨V,hv,e⟩ := h (born U) ⟨U,hu,rfl⟩ t ⟨h0,h1⟩
    exact ⟨V,hv,fun i j => (congrFun (congrFun e i) j).trans (ray_entry _ _ i j)⟩

/-- No row orthogonality assumption is added to the definition. -/
theorem reverse_inverse (A B : Matrix I I ℂ) (h : A*B=1) : B*A=1 := by
  have hl : Function.LeftInverse (Matrix.toLin' A) (Matrix.toLin' B) := by
    intro x
    rw [← Matrix.toLin'_mul_apply, h, Matrix.toLin'_one, LinearMap.id_apply]
  have hs := LinearMap.injective_iff_surjective.mp hl.injective
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro x
  obtain ⟨y,rfl⟩ := hs x
  rw [Matrix.toLin'_mul_apply, hl y, Matrix.toLin'_one, LinearMap.id_apply]

theorem Ortho.rows {U : Amp} (hu : Ortho U) (i j : I) :
    ∑ k, U i k * conj (U j k) = if i=j then 1 else 0 := by
  let A : Matrix I I ℂ := Matrix.of fun k l => U l k
  let B : Matrix I I ℂ := Matrix.of fun k l => conj (U k l)
  have hab : A*B=1 := by
    ext k l
    rw [Matrix.mul_apply,Matrix.one_apply]
    exact hu k l
  have hh := congrArg (fun M : Matrix I I ℂ => M j i) (reverse_inverse A B hab)
  change (B*A) j i = (1 : Matrix I I ℂ) j i at hh
  rw [Matrix.mul_apply,Matrix.one_apply] at hh
  simpa only [A,B,Matrix.of_apply,eq_comm (a:=j) (b:=i),mul_comm] using hh

lemma col_norm {U : Amp} (hu : Ortho U) (j : I) : ∑ i, born U i j = 1 := by
  have h := congrArg Complex.re (hu j j)
  simpa only [born,Fin.sum_univ_four,if_true,Complex.mul_conj,Complex.add_re,
    Complex.ofReal_re,Complex.one_re] using h

lemma row_norm {B : Table} (hb : B ∈ feasible) (i : I) : ∑ j, B i j = 1 := by
  obtain ⟨U,hu,rfl⟩ := hb
  have h := congrArg Complex.re (Ortho.rows hu i i)
  simpa only [born,Fin.sum_univ_four,if_true,Complex.mul_conj,Complex.add_re,
    Complex.ofReal_re,Complex.one_re] using h

lemma entryCont (i j : I) : Continuous (fun U : Amp => U i j) :=
  (continuous_apply j).comp (continuous_apply i)

theorem continuous_born : Continuous born := continuous_pi fun i =>
  continuous_pi fun j => Complex.continuous_normSq.comp (entryCont i j)

theorem compact_ortho : IsCompact {U : Amp | Ortho U} := by
  have closed : IsClosed {U : Amp | Ortho U} := by
    unfold Ortho
    simp only [setOf_forall]
    apply isClosed_iInter; intro j
    apply isClosed_iInter; intro k
    apply isClosed_eq _ continuous_const
    exact continuous_finset_sum _ fun i _ =>
      (entryCont i j).mul (Complex.continuous_conj.comp (entryCont i k))
  apply (isCompact_closedBall (0 : Amp) 1).of_isClosed_subset closed
  intro U hu
  rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro j
  have le : Complex.normSq (U i j) ≤ 1 :=
    (Finset.single_le_sum (f:=fun l => born U l j)
      (fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ i)).trans_eq (col_norm hu j)
  rw [Complex.norm_eq_abs]
  nlinarith only [le,Complex.sq_abs (U i j),sq_nonneg (Complex.abs (U i j)-1)]

theorem compact_feasible : IsCompact feasible := compact_ortho.image continuous_born

theorem ray_one (B : Table) : ray B 1 = B := by simp [ray]
theorem continuous_ray (t : ℝ) : Continuous (fun B => ray B t) :=
  continuous_const.add (continuous_const.smul (continuous_id.sub continuous_const))

#print axioms target_iff
#print axioms Ortho.rows
#print axioms compact_feasible
end Star4
