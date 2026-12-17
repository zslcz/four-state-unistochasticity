import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Unistochastic tables in orders five and above
Single-file proof. Lean 4.8.0, Mathlib v4.8.0.
All index types are finite. Matrices are over the complex numbers.
The mixing parameter is the weight on the flat table, including in Fails.
See the very end for the statement and axiom audit.
-/

/-! ## 1. Complex phases and finite square matrices -/
section
open Matrix ComplexConjugate
noncomputable section
namespace Gap
set_option maxHeartbeats 1600000
set_option linter.unusedVariables false


lemma cn (z : ℂ) : ‖conj z‖ = ‖z‖ := by
  simp [Complex.norm_eq_abs]
lemma cnsub (x y : ℂ) : ‖conj x - conj y‖ = ‖x-y‖ := by rw [← map_sub, cn]
lemma cyc (x : ℂ) : conj (conj x) = x := by simp
lemma unim {z : ℂ} (h : ‖z‖ = 1) : z * conj z = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h]; norm_num
lemma unim' {z : ℂ} (h : ‖z‖ = 1) : conj z * z = 1 := by rw [mul_comm, unim h]
lemma parts (z : ℂ) : z.re^2 + z.im^2 = ‖z‖^2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
lemma ib (z : ℂ) : |z.im| ≤ ‖z‖ := Complex.abs_im_le_abs _
lemma rb (z : ℂ) : |z.re| ≤ ‖z‖ := Complex.abs_re_le_abs _
lemma idiff (z w : ℂ) : |z.im - w.im| ≤ ‖z-w‖ := ib (z-w)
lemma trn {z w v : ℂ} {a b : ℝ} (h : ‖z-w‖ ≤ a) (g : ‖w-v‖ ≤ b) :
    ‖z-v‖ ≤ a+b := le_trans (norm_sub_le_norm_sub_add_norm_sub _ _ _) (add_le_add h g)
lemma tprod {z w v r : ℂ} {a b : ℝ} (h : ‖z-w‖ ≤ a) (g : ‖v-r‖ ≤ b)
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) : ‖z*v-w*r‖ ≤ a+b := by
  apply trn (w := w*v)
  · rwa [← sub_mul, norm_mul,hv,mul_one]
  · rwa [← mul_sub, norm_mul,hw,one_mul]
lemma nearI {z : ℂ} {a : ℝ} (hz : ‖z‖ = 1) (ha : 0 ≤ a)
    (h : 2*(1-z.im) ≤ a^2) : ‖z-Complex.I‖ ≤ a := by
  have e := parts (z-Complex.I)
  simp only [Complex.sub_re,Complex.sub_im,Complex.I_re,Complex.I_im] at e
  nlinarith [parts z]
lemma nsm {z : ℂ} {a : ℝ} : ‖(a:ℂ)*z‖ = |a| * ‖z‖ := by
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
def phase (z : ℂ) : ℂ := if z = 0 then 1 else z/(‖z‖:ℂ)
lemma phase_unit (z : ℂ) : ‖phase z‖ = 1 := by
  unfold phase
  split
  · simp
  · rename_i h
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),div_self (norm_ne_zero_iff.mpr h)]
lemma phase_mul (z : ℂ) : (‖z‖:ℂ)*phase z = z := by
  unfold phase
  split
  · rename_i h; simp [h]
  · rename_i h
    exact mul_div_cancel₀ _ (by exact_mod_cast norm_ne_zero_iff.mpr h)
lemma phase_dist (z : ℂ) (a : ℝ) : ‖z - (a:ℂ)*phase z‖ = |‖z‖-a| := by
  calc
    _ = ‖((‖z‖ - a : ℝ) : ℂ)*phase z‖ := by rw [Complex.ofReal_sub, sub_mul,phase_mul]
    _ = _ := by rw [nsm,phase_unit,mul_one]

variable {ι : Type} [Fintype ι] [DecidableEq ι]
abbrev Mat (ι : Type) := Matrix ι ι ℂ
def sq (A : Mat ι) (i j : ι) := ‖A i j‖^2
def tri (x y z : ℂ) := (x*y*conj z).im
def q (A : Mat ι) (i j : ι) := ∑ k, tri (A i j) (A j k) (A i k)
def iso (A : Mat ι) : Prop := A * Aᴴ = 1
def count (ι : Type) [Fintype ι] : ℝ := Fintype.card ι
lemma bsum {f : ι → ℂ} {a : ℝ} (e : ∀ i, ‖f i‖ ≤ a) :
    ‖∑ i, f i‖ ≤ count ι*a := by
  refine (norm_sum_le _ _).trans ?_
  simpa [count] using Finset.sum_le_card_nsmul Finset.univ (fun i => ‖f i‖) a (fun i _ => e i)
lemma rsum {f : ι → ℝ} {a : ℝ} (e : ∀ i, |f i| ≤ a) :
    |∑ i, f i| ≤ count ι*a := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simpa [count] using Finset.sum_le_card_nsmul Finset.univ (fun i => |f i|) a (fun i _ => e i)

lemma both {A B : Mat ι} (h : A * B = 1) : B*A = 1 := by
  have hs : Function.Surjective A.mulVecLin := by
    intro y; refine ⟨B *ᵥ y, ?_⟩
    rw [mulVecLin_apply, mulVec_mulVec, h, one_mulVec]
  have hi := LinearMap.injective_iff_surjective.mpr hs
  have inj : ∀ C D : Mat ι, A*C = A*D → C = D := by
    intro C D e
    ext i j
    have g : (fun k => C k j) = (fun k => D k j) := hi (by
      funext l
      exact congrArg (fun M : Mat ι => M l j) e)
    exact congrFun g i
  apply inj; rw [← Matrix.mul_assoc, h,one_mul,mul_one]

def tr (h : ℝ) (A : Mat ι) : Mat ι := 1 + ((h:ℂ)*Complex.I) • A
lemma tr_apply (h : ℝ) (A : Mat ι) (i j : ι) : tr h A i j =
    (if i=j then 1 else 0) + (h:ℂ)*Complex.I * A i j := by
  simp [tr,Matrix.add_apply,Matrix.one_apply]
lemma tr_sq {i j : ι} (ne : i ≠ j) (h : ℝ) (A : Mat ι) :
    sq (tr h A) i j = h^2 * sq A i j := by
  simp [sq,tr_apply,ne,norm_mul,Complex.norm_real,mul_pow]
end Gap
end
end

/-! ## 2. Invertibility, scales and the Cayley source -/
section
open Matrix ComplexConjugate
noncomputable section
namespace Gap
set_option maxHeartbeats 1600000
set_option linter.unusedVariables false
variable {ι : Type} [Fintype ι] [DecidableEq ι]

structure Scale (ι : Type) [Fintype ι] (u h : ℝ) : Prop where
  n : 1 ≤ count ι
  u0 : 0 < u
  h0 : 0 < h
  us : u ≤ 1/1000000
  hs : h ≤ u^2
  small : count ι ^ 2 * u ≤ 1/20000

variable {u h : ℝ}

lemma Scale.nh (p : Scale ι u h) : count ι*h ≤ 1/100 := by
  have g : count ι * u ≤ 1/20000 :=
    (mul_le_mul_of_nonneg_right (by nlinarith [p.n] : count ι ≤ count ι^2) p.u0.le).trans p.small
  have t : h ≤ u := by nlinarith [p.hs,p.us,p.u0]
  linarith [mul_le_mul_of_nonneg_left t (by linarith [p.n] : 0 ≤ count ι)]

lemma Scale.n0 (p : Scale ι u h) : 0 < count ι := by linarith [p.n]
def c (h : ℝ) : ℂ := (h:ℂ)*Complex.I/2
def left (h : ℝ) (H : Mat ι) : Mat ι := 1 - c h • H
lemma nc (hp : 0 < h) : ‖c h‖ = h/2 := by
  simp [c,norm_div,norm_mul,Complex.norm_real,abs_of_pos hp]

lemma near_inv (T : Mat ι) (e : ∀ i j, ‖T i j‖ ≤ h/2)
    (hp : 0 < h) (hsmall : count ι*h ≤ 1/100) :
    ∃ R : Mat ι, (1-T)*R=1 := by
  have hi : Function.Injective (1-T).mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    rw [mulVecLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hx
    funext i
    obtain ⟨j,_,hm⟩ := Finset.exists_max_image Finset.univ (fun k => ‖x k‖)
      ⟨i,Finset.mem_univ i⟩
    have q : ‖x j‖ ≤ count ι*(h/2*‖x j‖) := by
      conv => lhs; rw [hx]
      apply bsum
      intro k; rw [norm_mul]
      exact mul_le_mul (e _ _) (hm k (Finset.mem_univ _)) (norm_nonneg _) (by positivity)
    apply norm_eq_zero.mp
    change ‖x i‖ = 0
    nlinarith [norm_nonneg (x i),norm_nonneg (x j),hm i (Finset.mem_univ _),
      mul_le_mul_of_nonneg_right hsmall (norm_nonneg (x j))]
  have sur := LinearMap.injective_iff_surjective.mp hi
  choose r hr using fun j => sur (fun i => (1 : Mat ι) i j)
  refine ⟨Matrix.of fun i j => r j i, ?_⟩
  ext i j
  exact congrFun (hr j) i

lemma tr_eq (h : ℝ) (A : Mat ι) : tr h A = 1 + (2*c h) • A := by
  unfold tr c
  rw [show 2*((h:ℂ)*Complex.I/2)=(h:ℂ)*Complex.I by ring]
lemma src {H : Mat ι} (p : Scale ι u h) (hh : Hᴴ=H)
    (hm : ∀ i j, ‖H i j‖ ≤ 1) :
    ∃ M : Mat ι, iso (tr h M) ∧ left h H * tr h M = (left h H)ᴴ ∧
      (∀ i j, ‖M i j - H i j‖ ≤ count ι * h) ∧ (∀ i j, ‖M i j‖ ≤ 2) := by
  obtain ⟨R,hr⟩ : ∃ R : Mat ι, left h H*R=1 := by
    apply near_inv _ _ p.h0 p.nh
    intro i j
    rw [Matrix.smul_apply,smul_eq_mul,norm_mul,nc p.h0]
    exact mul_le_of_le_one_right (by linarith [p.h0]) (hm i j)
  let M := R*H
  have e : left h H*M=H := by dsimp [M]; rw [← Matrix.mul_assoc, hr, one_mul]
  have e' : M-H = c h • (H*M) := by
    unfold left at e
    rw [sub_mul,one_mul,smul_mul_assoc] at e
    rw [sub_eq_iff_eq_add] at e ⊢
    exact e.trans (add_comm _ _)
  have a : (left h H)ᴴ = 1 + c h • H := by
    unfold left
    rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,Matrix.conjTranspose_smul,hh]
    have : star (c h) = - c h := by
      change conj (c h) = -c h
      simp [c,Complex.conj_ofReal,neg_div]
    rw [this,neg_smul,sub_neg_eq_add]
  have ax : left h H * tr h M = (left h H)ᴴ := by
    rw [tr_eq,mul_add,mul_one,mul_smul_comm,e,a]
    unfold left
    rw [two_mul,add_smul]
    exact sub_add_add_cancel _ _ _
  have au : iso (tr h M) := by
    have aa : (left h H)ᴴ * left h H = left h H * (left h H)ᴴ := by
      rw [a]; unfold left; simp only [mul_sub,add_mul,mul_add,sub_mul,one_mul,mul_one]; abel
    have eq : left h H * (tr h M * (tr h M)ᴴ) * (left h H)ᴴ =
        left h H * 1 * (left h H)ᴴ := by
      rw [← Matrix.mul_assoc,ax,Matrix.mul_assoc,← Matrix.conjTranspose_mul,ax,
        Matrix.conjTranspose_conjTranspose,aa,mul_one]
    have t := congrArg (fun X : Mat ι => R * X * Rᴴ) eq
    have z : (left h H)ᴴ * Rᴴ=1 := by
      rw [← Matrix.conjTranspose_mul,both hr,Matrix.conjTranspose_one]
    simp only [← Matrix.mul_assoc,both hr,one_mul] at t
    rw [Matrix.mul_assoc,z,mul_one] at t
    exact t
  have b : ∀ j (m : ℝ), 0 ≤ m → (∀ k, ‖M k j‖ ≤ m) →
      ∀ i, ‖M i j - H i j‖ ≤ count ι*h*m/2 := by
    intro j m h0 hb i
    rw [← Matrix.sub_apply,e', Matrix.smul_apply,smul_eq_mul,norm_mul,nc p.h0,Matrix.mul_apply]
    rw [show count ι*h*m/2 = h/2*(count ι*m) by ring]
    apply mul_le_mul_of_nonneg_left _ (by linarith [p.h0])
    apply bsum
    intro k
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hm i k)).trans (hb k)
  have bound : ∀ i j, ‖M i j‖ ≤ 2 := by
    intro i j
    obtain ⟨k,_,hb⟩ := Finset.exists_max_image Finset.univ (fun k => ‖M k j‖)
      ⟨i,Finset.mem_univ _⟩
    have g := b j _ (norm_nonneg (M k j)) (fun l => hb l (Finset.mem_univ _)) k
    have d := (abs_le.mp (abs_norm_sub_norm_le (M k j) (H k j))).2
    linarith [mul_le_mul_of_nonneg_right p.nh (norm_nonneg (M k j)), hm k j,
      hb i (Finset.mem_univ _)]
  refine ⟨M,au,ax,?_,bound⟩
  intro i j
  linarith [b j 2 (by norm_num) (fun k => bound k j) i]
end Gap
end
end

/-! ## 3. An antisymmetry identity for every unitary lift -/
section
open Matrix ComplexConjugate
noncomputable section
namespace Gap
set_option maxHeartbeats 1600000
set_option linter.unusedVariables false
variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma defect {M : Mat ι} {h : ℝ} (h0 : 0 < h) (e : iso (tr h M)) (i j : ι) :
    M i j - conj (M j i) = (h:ℂ)*Complex.I * (M*Mᴴ) i j := by
  let d := (h:ℂ)*Complex.I
  have dn : d ≠ 0 := mul_ne_zero (by exact_mod_cast h0.ne') Complex.I_ne_zero
  have dc : star d = -d := by change conj d = -d; simp [d,Complex.conj_ofReal]
  unfold iso tr at e
  change (1+d • M) * (1+d • M)ᴴ = 1 at e
  rw [Matrix.conjTranspose_add,Matrix.conjTranspose_one,Matrix.conjTranspose_smul,dc,
     add_mul,one_mul,mul_add,mul_one,smul_mul_assoc,mul_smul_comm] at e
  have a := congrArg (fun X : Mat ι => X i j) e
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.conjTranspose_apply,
    Complex.star_def] at a
  change _ = d * _
  apply mul_left_cancel₀ dn
  linear_combination a

lemma tr_diff {x y z : ℂ} {h : ℝ} (e : x - z = (h:ℂ)*Complex.I * y) :
    ‖x‖^2 - ‖z‖^2 = 2*h*(x*conj y).im - h^2*‖y‖^2 := by
  rw [show z=x-(h:ℂ)*Complex.I*y by rw [← e, sub_sub_cancel],
      ← parts, ← parts, ← parts]
  simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,Complex.conj_re,Complex.conj_im]
  ring

lemma nprod {M : Mat ι} (hm : ∀ i j, ‖M i j‖ ≤ 2) (i j : ι) :
    ‖(M*Mᴴ) i j‖ ≤ count ι*4 := by
  rw [Matrix.mul_apply]
  apply bsum
  intro k
  rw [Matrix.conjTranspose_apply,Complex.star_def,norm_mul,cn]
  exact (mul_le_mul (hm _ _) (hm _ _) (norm_nonneg _) (by norm_num)).trans (by norm_num)

lemma ident {M : Mat ι} {h : ℝ} (h0 : 0 < h) (e : iso (tr h M)) (i j : ι) :
    sq M i j - sq M j i = 2*h*q M i j - h^2*‖(M*Mᴴ) i j‖^2 := by
  have t := tr_diff (defect h0 e i j)
  rw [cn] at t
  rw [sq,sq,t]
  congr 2
  rw [Matrix.mul_apply, map_sum, Finset.mul_sum, Complex.im_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Matrix.conjTranspose_apply,Complex.star_def,_root_.map_mul,cyc]
  unfold tri
  rw [mul_comm (conj _),mul_assoc]

lemma tb {x y z : ℂ} (a : ‖x‖ ≤ 2) (b : ‖y‖ ≤ 2) (c : ‖z‖ ≤ 2) :
    |tri x y z| ≤ 8 := by
  refine (ib _).trans ?_
  rw [norm_mul,norm_mul,cn]
  exact (mul_le_mul (mul_le_mul a b (norm_nonneg _) (by norm_num)) c
    (norm_nonneg _) (by norm_num)).trans (by norm_num)

lemma tdiff {x y z X Y Z : ℂ} {d : ℝ} (a : ‖x-X‖ ≤ d) (b : ‖y-Y‖ ≤ d) (c : ‖z-Z‖ ≤ d)
    (ax : ‖X‖ ≤ 2) (ay : ‖y‖ ≤ 2) (by' : ‖Y‖ ≤ 2) (az : ‖z‖ ≤ 2) :
    |tri x y z - tri X Y Z| ≤ 12*d := by
  have dp := (norm_nonneg _).trans a
  refine (idiff _ _).trans ?_
  have r : ‖x*y-X*Y‖ ≤ d*2+2*d := by
    apply trn (w:= X*y)
    · rw [← sub_mul, norm_mul]; exact mul_le_mul a ay (norm_nonneg _) dp
    · rw [← mul_sub,norm_mul]; exact mul_le_mul ax b (norm_nonneg _) (by norm_num)
  rw [show 12*d=(d*2+2*d)*2+(2*2)*d by ring]
  apply trn (w:=X*Y*conj z)
  · rw [← sub_mul,norm_mul,cn]
    exact mul_le_mul r az (norm_nonneg _) (by positivity)
  · rw [←mul_sub,norm_mul,cnsub,norm_mul]
    exact mul_le_mul (mul_le_mul ax by' (norm_nonneg _) (by norm_num)) c (norm_nonneg _) (by norm_num)

lemma qdiff {A B : Mat ι} {d : ℝ} (a : ∀ i j, ‖A i j‖ ≤ 2) (b : ∀ i j, ‖B i j‖ ≤ 2)
    (e : ∀ i j, ‖A i j - B i j‖ ≤ d) (i j : ι) :
    |q A i j - q B i j| ≤ count ι*(12*d) := by
  unfold q; rw [← Finset.sum_sub_distrib]
  exact rsum fun _ => tdiff (e _ _) (e _ _) (e _ _) (b _ _) (a _ _) (b _ _) (a _ _)
end Gap
end
end

/-! ## 4. Dephasing the diagonal and bounding all entries -/
section
open Matrix ComplexConjugate
noncomputable section
namespace Gap
set_option maxHeartbeats 1600000
set_option linter.unusedVariables false
variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable {u h : ℝ}
lemma rows (A : Mat ι) (i j : ι) :
    (A*Aᴴ) i j = ∑ k, A i k * conj (A j k) := by
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def]

lemma dephase {A : Mat ι} (e : iso A) :
    ∃ B : Mat ι, iso B ∧ (∀ i j, ‖B i j‖ = ‖A i j‖) ∧
        (∀ i, B i i = (‖B i i‖ : ℂ)) := by
  let t := fun i => conj (phase (A i i))
  let B : Mat ι := Matrix.of fun i j => t i * A i j
  have b : ∀ i j, B i j=t i * A i j := fun i j => rfl
  have n : ∀ i, ‖t i‖ = 1 := by intro i; rw [show t i = _ from rfl, cn, phase_unit]
  have a : ∀ i j, ‖B i j‖ = ‖A i j‖ := by intro i j; rw [b,norm_mul,n,one_mul]
  refine ⟨B,?_,a,?_⟩
  · unfold iso; ext i j
    rw [rows]
    simp only [b,_root_.map_mul]
    have g := congrArg (fun X : Mat ι => X i j) e
    change (A*Aᴴ) i j = (1 : Mat ι) i j at g
    calc
      _ = t i * conj (t j) * (∑ k, A i k * conj (A j k)) := by
         rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
      _ = _ := by
        rw [← rows,g,one_apply]
        split
        · subst j; rw [unim (n _),one_mul]
        · simp
  · intro i
    rw [a,b]
    calc
      _ = t i * ((‖A i i‖:ℂ)*phase (A i i)) := by rw [phase_mul]
      _ = _ := by rw [mul_left_comm,show t i = conj _ from rfl,unim' (phase_unit _),mul_one]

lemma decomp {V : Mat ι} (hp : 0 < h) : ∃ M : Mat ι, V = tr h M := by
  refine ⟨Matrix.of fun i j => (V i j - (1:Mat ι) i j)/((h:ℂ)*Complex.I), ?_⟩
  ext i j
  rw [tr_apply,Matrix.of_apply,one_apply,
    mul_div_cancel₀ _ (mul_ne_zero (by exact_mod_cast hp.ne') Complex.I_ne_zero)]
  ring

lemma diagonal {A : Mat ι} (p : Scale ι u h) (e : iso (tr h A))
    (ed : ∀ i, tr h A i i = (‖tr h A i i‖ : ℂ))
    (off : ∀ i j, i ≠ j → ‖A i j‖ ≤ 2) (i : ι) :
    ‖A i i‖ ≤ 4*(count ι*h) := by
  let V := tr h A
  have r : ∑ k, ‖V i k‖^2 = 1 := by
    have g : (V*Vᴴ) i i = (1:Mat ι) i i := congrArg (fun X : Mat ι => X i i) e
    rw [rows,one_apply,if_pos rfl] at g
    simp only [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_sum] at g
    exact_mod_cast g
  have t : 1-‖V i i‖^2 ≤ count ι*(4*h^2) := by
    let f := fun k => ‖V i k‖^2
    rw [←r,←Finset.sum_erase_eq_sub (f:=f) (Finset.mem_univ i)]
    refine (Finset.sum_le_card_nsmul _ _ (4*h^2) ?_).trans ?_
    · intro k hk
      have ne := (Finset.ne_of_mem_erase hk).symm
      change sq (tr h A) i k ≤ _
      rw [tr_sq ne,sq,mul_comm]
      exact mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg (A i k),off i k ne]) (sq_nonneg h)
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by unfold count; exact_mod_cast Finset.card_le_univ _) (by positivity)
  have d : h*‖A i i‖ = 1-‖V i i‖ := by
    have g : V i i = (‖V i i‖:ℂ) := ed i
    have b : ‖V i i‖^2 ≤ 1 := by
      rw [← r]
      exact Finset.single_le_sum (f:=fun k => ‖V i k‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
    have z : (h:ℂ)*Complex.I * A i i = (‖V i i‖:ℂ)-1 := by
      rw [←g]; dsimp [V]; rw [tr_apply,if_pos rfl]; ring
    have w := congrArg norm z
    rw [norm_mul,nsm,abs_of_pos p.h0,Complex.norm_I,mul_one,←Complex.ofReal_one,
      ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (by nlinarith)] at w
    linarith
  apply le_of_mul_le_mul_left _ p.h0
  have l : 0 ≤ 1-‖V i i‖ := by rw [← d]; exact mul_nonneg p.h0.le (norm_nonneg _)
  nlinarith [mul_nonneg l (norm_nonneg (V i i))]

def weight (ι : Type) [Fintype ι] (u h : ℝ) := count ι * h^2 * u^2
lemma Scale.w (p : Scale ι u h) : 0 ≤ weight ι u h ∧ weight ι u h ≤ count ι*h := by
  have a := p.n0
  have b : h ≤ 1 := by nlinarith [p.hs,p.us,p.u0]
  have c : u^2 ≤ 1 := by nlinarith [p.us,p.u0]
  unfold weight
  exact ⟨by positivity, (mul_le_of_le_one_right (by positivity) c).trans
    (mul_le_mul_of_nonneg_left (by nlinarith [p.h0]) a.le)⟩
lemma Scale.w2 (p : Scale ι u h) : weight ι u h ≤ u^2 := by
  exact mul_le_of_le_one_left (sq_nonneg u)
    (by nlinarith [mul_le_mul_of_nonneg_right p.nh p.h0.le, p.hs,p.us,p.u0])

def mixes (U V : Mat ι) (t : ℝ) : Prop :=
  ∀ i j, sq V i j = (1-t)*sq U i j + t/count ι

lemma candidates {M V : Mat ι} (p : Scale ι u h) (v : iso V)
    (hm : ∀ i j, ‖M i j‖ ≤ 1+count ι*h)
    (mx : mixes (tr h M) V (weight ι u h)) :
    ∃ L : Mat ι, iso (tr h L) ∧ (∀ i j, ‖L i j‖ ≤ 2) ∧
    (∀ i, ‖L i i‖ ≤ 4*(count ι*h)) ∧
    (∀ i j, i ≠ j → sq L i j = (1-weight ι u h)*sq M i j+u^2) := by
  obtain ⟨B,b,e,d⟩ := dephase v
  obtain ⟨L,rfl⟩ := decomp (V:=B) p.h0
  have g : ∀ i j, i ≠ j → sq L i j = (1-weight ι u h)*sq M i j+u^2 := by
    intro i j ne
    have t : sq (tr h L) i j = sq V i j := by rw [sq,e,sq]
    rw [mx,tr_sq ne,tr_sq ne] at t
    have w : weight ι u h/count ι = h^2*u^2 := by
      unfold weight; rw [mul_assoc,mul_div_cancel_left₀ _ p.n0.ne']
    rw [w] at t
    apply mul_left_cancel₀ (pow_ne_zero 2 p.h0.ne')
    linarith
  have f : ∀ i j, i≠j → ‖L i j‖ ≤ 2 := by
    intro i j ne
    have a := g i j ne
    unfold sq at a
    have r : ‖M i j‖ ≤ 11/10 := by linarith [p.nh,hm i j]
    nlinarith [p.u0,p.us,norm_nonneg (M i j),mul_nonneg p.w.1 (sq_nonneg ‖M i j‖)]
  have a := diagonal p b d f
  refine ⟨L,b,?_,a,g⟩
  intro i j; by_cases h : i=j
  · subst j; linarith [a i,p.nh]
  · exact f i j h
end Gap
end
end

/-! ## 5. Reduction to a marked block, including all omitted indices -/
section
open Matrix ComplexConjugate
noncomputable section
namespace Gap
set_option maxHeartbeats 1600000
set_option linter.unusedVariables false
variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable {u h : ℝ}
lemma Scale.uh (p : Scale ι u h) : count ι*h ≤ count ι*u^2 :=
  mul_le_mul_of_nonneg_left p.hs p.n0.le
lemma Scale.nu (p : Scale ι u h) : count ι*u^2 ≤ u := by
  have e : count ι * u ≤ 1 :=
    (mul_le_mul_of_nonneg_right (by nlinarith [p.n] : count ι ≤ count ι^2) p.u0.le).trans
      (by linarith [p.small])
  nlinarith [mul_le_mul_of_nonneg_right e p.u0.le]
lemma Scale.u2 (p : Scale ι u h) : u^2 ≤ count ι*u^2 :=
  le_mul_of_one_le_left (sq_nonneg _) p.n

lemma len {a b v n t : ℝ} (u0 : 0 < u) (v0 : 0 ≤ v) (v1 : v ≤ u^2)
    (nu : n*u^2 ≤ u) (un : u^2 ≤ n*u^2)
    (a0 : 0 ≤ a) (a1 : a ≤ 2) (b0 : 0 ≤ b)
    (e : b^2 = (1-v)*a^2+u^2) (e' : |a-t| ≤ n*u^2) (tt : t=0 ∨ t=1) :
    |b-(if t=0 then u else 1)| ≤ 8*(n*u^2) := by
  rcases abs_le.mp e' with ⟨lo,hi⟩
  rcases tt with rfl|rfl
  · rw [if_pos rfl]
    have x : a ≤ n*u^2 := by linarith
    have g := mul_nonneg v0 (sq_nonneg a)
    have y : u ≤ b := by
      have j : v ≤ 1 := by
        have j' : u ≤ 1 := by nlinarith
        linarith
      nlinarith [mul_nonneg (sub_nonneg.mpr j) (sq_nonneg a)]
    rw [abs_of_nonneg (sub_nonneg.mpr y)]
    nlinarith [mul_nonneg u0.le a0]
  · rw [if_neg one_ne_zero]
    have g : 0 ≤ v*a^2 := mul_nonneg v0 (sq_nonneg _)
    have g' : v*a^2 ≤ 4*u^2 := by nlinarith [mul_le_mul_of_nonneg_left (show a^2 ≤ 4 by nlinarith) v0]
    have up : a^2-1 ≤ 3*(n*u^2) := by nlinarith [mul_nonneg (show 0 ≤ n*u^2-(a-1) by linarith) (show 0 ≤ a+1 by linarith), mul_le_mul_of_nonneg_left a1 (show 0 ≤ n*u^2 by nlinarith)]
    have low : 1-a^2 ≤ 3*(n*u^2) := by nlinarith [mul_nonneg (show 0 ≤ n*u^2+(a-1) by linarith) (show 0 ≤ a+1 by linarith), mul_le_mul_of_nonneg_left a1 (show 0 ≤ n*u^2 by nlinarith)]
    rw [abs_le]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left (show 0 ≤ n*u^2 by nlinarith) b0]

lemma qclose {M L : Mat ι} (p : Scale ι u h) (a : iso (tr h M)) (b : iso (tr h L))
    (m : ∀ i j, ‖M i j‖ ≤ 2) (l : ∀ i j, ‖L i j‖ ≤ 2)
    (e : ∀ i j, i≠j → sq L i j = (1-weight ι u h)*sq M i j+u^2)
    {i j : ι} (ne : i ≠ j) :
    |q L i j-q M i j| ≤ 24*count ι^2*u^2 := by
  let w := weight ι u h
  let R := ‖(M*Mᴴ) i j‖^2
  let S := ‖(L*Lᴴ) i j‖^2
  have g : 2*(q L i j-q M i j) = h*S-(1-w)*h*R-2*w*q M i j := by
    apply mul_left_cancel₀ p.h0.ne'
    have k := ident p.h0 b i j
    rw [e i j ne,e j i ne.symm] at k
    have k' := ident p.h0 a i j
    dsimp only [w,R,S]
    linear_combination -k + (1-weight ι u h)*k'
  have z : 0 ≤ 1-w := by dsimp only [w]; linarith [p.w.2,p.nh]
  have r : R ≤ (count ι*4)^2 := by dsimp only [R]; exact pow_le_pow_left (norm_nonneg _) (nprod m i j) _
  have s : S ≤ (count ι*4)^2 := by dsimp only [S]; exact pow_le_pow_left (norm_nonneg _) (nprod l i j) _
  have k : (1-w)*R ≤ (count ι*4)^2 := (mul_le_of_le_one_left (sq_nonneg _)
    (by dsimp only [w]; linarith [p.w.1] : 1-w ≤ 1)).trans r
  have x : |q M i j| ≤ count ι*8 := rsum fun _ => tb (m _ _) (m _ _) (m _ _)
  have y := mul_le_mul p.w.2 x (abs_nonneg _) (mul_nonneg p.n0.le p.h0.le)
  rw [← abs_of_nonneg p.w.1,← abs_mul] at y
  apply abs_le.mpr
  have t := mul_le_mul_of_nonneg_left p.hs (sq_nonneg (count ι))
  have aa := mul_le_mul_of_nonneg_left k p.h0.le
  have bb := mul_le_mul_of_nonneg_left s p.h0.le
  have cc := mul_nonneg p.h0.le (mul_nonneg z (show 0 ≤ R from sq_nonneg _))
  have dd := mul_nonneg p.h0.le (show 0 ≤ S from sq_nonneg _)
  dsimp only [w] at *
  constructor <;> linarith [(abs_le.mp y).1,(abs_le.mp y).2]

variable {κ : Type} [Fintype κ] [DecidableEq κ]
def block (A : Mat ι) (f : κ ↪ ι) : Mat κ := Matrix.of (fun i j => A (f i) (f j))
lemma outside {A : Mat ι} {f : κ ↪ ι} (a : ∀ i j, ‖A i j‖ ≤ 2)
    (ext : ∀ i k, k ∉ Set.range f → ‖A (f i) k‖ ≤ 2*u)
    (u0 : 0 ≤ u) (i j : κ) :
    |q A (f i) (f j) - q (block A f) i j| ≤ count ι*(8*u^2) := by
  let s := Finset.univ.map f
  let d := fun k => tri (A (f i) (f j)) (A (f j) k) (A (f i) k)
  have g : q (block A f) i j = ∑ k ∈ s, d k := by
    dsimp only [s]; rw [Finset.sum_map]; rfl
  rw [g]; change |(∑ k, d k) - _| ≤ _
  rw [← Finset.sum_sdiff_eq_sub (Finset.subset_univ s)]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine (Finset.sum_le_card_nsmul _ _ (8*u^2) ?_).trans ?_
  · intro k hk
    have h : k ∉ Set.range f := by
      rintro ⟨l,rfl⟩; exact (Finset.mem_sdiff.mp hk).2 (Finset.mem_map.mpr ⟨l, Finset.mem_univ _, rfl⟩)
    refine (ib _).trans ?_
    rw [norm_mul,norm_mul,cn]
    exact (mul_le_mul (mul_le_mul (a _ _) (ext j k h) (norm_nonneg _) (by norm_num))
      (ext i k h) (norm_nonneg _) (by positivity)).trans (by linarith)
  · rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by unfold count; exact_mod_cast Finset.card_le_univ _) (by positivity)

/-- The local obstruction certificate. The input here is an arbitrary lift. -/
structure Model (G A : Mat κ) (u ε : ℝ) : Prop where
  herm : ∀ i j, G j i = conj (G i j)
  diag : ∀ i, G i i = 0
  len : ∀ i j, i≠j → ‖G i j‖ = if ‖A i j‖=0 then u else 1
  err : ∀ i j, i≠j → |q G i j - q A i j| ≤ ε

structure Template (H : Mat ι) : Prop where
  herm : Hᴴ = H
  mag : ∀ i j, ‖H i j‖=0 ∨ ‖H i j‖=1

lemma Template.b {H : Mat ι} (a : Template H) (i j : ι) : ‖H i j‖ ≤ 1 := by
  rcases a.mag i j with h|h <;> linarith
lemma Template.sym {H : Mat ι} (a : Template H) (i j : ι) : ‖H j i‖ = ‖H i j‖ := by
  have e : H j i = conj (H i j) := by
    calc
      _ = Hᴴ j i := by rw [a.herm]
      _ = _ := rfl
  rw [e,cn]

lemma bridge [LinearOrder κ] {ε : ℝ} {H M V : Mat ι} (p : Scale ι u h) (hh : Template H)
    (f : κ ↪ ι) (outsideH : ∀ i k, k ∉ Set.range f → H (f i) k = 0)
    (a : iso (tr h M)) (b : ∀ i j, ‖M i j - H i j‖ ≤ count ι*h)
    (m : ∀ i j, ‖M i j‖ ≤ 2)
    (v : iso V) (mx : mixes (tr h M) V (weight ι u h)) :
    (200*count ι^2*u^2 ≤ ε) → ∃ G : Mat κ, Model G (block H f) u ε := by
  intro tol
  have x : ∀ i j, ‖M i j‖ ≤ 1+count ι*h := by
    intro i j
    linarith [(abs_le.mp (abs_norm_sub_norm_le (M i j) (H i j))).2,b i j,hh.b i j]
  obtain ⟨L,isoL,l,diag,e⟩ := candidates p v x mx
  let d := count ι*u^2
  let t := fun i j => if ‖H i j‖ = 0 then u else (1:ℝ)
  have pos : ∀ i j, 0 ≤ t i j := by
    intro i j; dsimp only [t]; split; exact p.u0.le; norm_num
  have g : ∀ i j, i ≠ j → |‖L i j‖ - t i j| ≤ 8*d := by
    intro i j ne
    exact len p.u0 p.w.1 p.w2 p.nu p.u2 (norm_nonneg _) (m i j) (norm_nonneg _)
      (e i j ne) ((abs_norm_sub_norm_le _ _).trans ((b i j).trans p.uh)) (hh.mag i j)
  let T := fun i j => (t i j:ℂ)*phase (L i j)
  have tlen : ∀ i j, ‖T i j‖ = t i j := by
    intro i j; dsimp only [T]; rw [nsm,phase_unit,mul_one,abs_of_nonneg (pos _ _)]
  have close : ∀ i j, i ≠ j → ‖L i j - T i j‖ ≤ 8*d := by
    intro i j ne; dsimp only [T]; rw [phase_dist]; exact g i j ne
  let G : Mat κ := Matrix.of fun i j =>
    if i=j then 0 else if i<j then T (f i) (f j) else conj (T (f j) (f i))
  have ds : 0 ≤ d := (sq_nonneg _).trans p.u2
  have gn : ∀ i j, i ≠ j → ‖G i j‖ = t (f i) (f j) := by
    intro i j ne
    dsimp only [G]; rw [Matrix.of_apply,if_neg ne]
    split
    · exact tlen _ _
    · rw [cn,tlen]; dsimp only [t]; rw [hh.sym (f i) (f j)]
  have gd : ∀ i, G i i = 0 := by intro i; simp [G]
  have gh : ∀ i j, G j i = conj (G i j) := by
    intro i j
    rcases lt_trichotomy i j with a'|a'|a'
    · simp [G,a',a'.ne,a'.ne',not_lt_of_ge a'.le]
    · subst j; simp [gd]
    · simp [G,a',a'.ne,a'.ne',not_lt_of_ge a'.le]
  have gb : ∀ i j, ‖G i j‖ ≤ 2 := by
    intro i j; by_cases h : i=j
    · subst j; simp [gd]
    · rw [gn i j h]; dsimp only [t]; split <;> linarith [p.us]
  have gc : ∀ i j, ‖block L f i j - G i j‖ ≤ 12*d := by
    intro i j
    change ‖L (f i) (f j) - G i j‖ ≤ _
    by_cases z : i=j
    · subst j; rw [gd,sub_zero]
      have z' : count ι*h ≤ d := p.uh
      linarith [diag (f i)]
    dsimp only [G]; rw [Matrix.of_apply,if_neg z]
    split
    · linarith [close _ _ (f.injective.ne z)]
    · rw [show 12*d = 4*d+8*d by ring]
      apply trn (w:=conj (L (f j) (f i)))
      · rw [defect p.h0 isoL,norm_mul,nsm,abs_of_pos p.h0,Complex.norm_I,mul_one]
        have hh' : count ι*h ≤ d := p.uh
        linarith [mul_le_mul_of_nonneg_left (nprod l (f i) (f j)) p.h0.le]
      · rw [cnsub]; exact close _ _ (f.injective.ne (Ne.symm z))
  refine ⟨G,gh,gd,gn,?_⟩
  intro i j ne
  have gz : ∀ i k, k ∉ Set.range f → ‖L (f i) k‖ ≤ 2*u := by
    intro i k hk
    have hne : f i ≠ k := fun a' => hk ⟨i,a'⟩
    have a' := (abs_le.mp (g _ _ hne)).2
    dsimp only [t,d] at a'
    rw [outsideH i k hk, norm_zero,if_pos rfl] at a'
    have a1 : count ι*u ≤ 1/20000 := (mul_le_mul_of_nonneg_right
      (show count ι ≤ count ι^2 by nlinarith [p.n]) p.u0.le).trans p.small
    linarith [mul_le_mul_of_nonneg_right a1 p.u0.le,p.u0]
  have z1 := outside (f:=f) l gz p.u0.le i j
  have z2 := outside (A:=H) (f:=f) (fun i j => (hh.b i j).trans (by norm_num))
    (fun k r hr => by rw [outsideH k r hr,norm_zero]; linarith [p.u0]) p.u0.le i j
  have z3 := qdiff (A:=block L f) (fun i j => l (f i) (f j)) gb gc i j
  have z4 := qdiff m (fun i j => (hh.b i j).trans (by norm_num)) b (f i) (f j)
  have z5 := qclose p a isoL m l e (f.injective.ne ne)
  have kn : count κ ≤ count ι := by
    unfold count; exact_mod_cast Fintype.card_le_of_injective f f.injective
  have n1 := mul_le_mul_of_nonneg_right kn ds
  have n2 := mul_le_mul_of_nonneg_left p.hs (sq_nonneg (count ι))
  have n3 := mul_le_mul_of_nonneg_right (show count ι ≤ count ι^2 by nlinarith [p.n]) (sq_nonneg u)
  have n4 := tol
  dsimp only [d] at z3 n1
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp z1,abs_le.mp z2,abs_le.mp z3,abs_le.mp z4,
    abs_le.mp z5,n1,n2,n3,n4,p.u0]
end Gap
end
end

/-! ## 6. Nonexistence certificates and embeddings -/
section
open Matrix ComplexConjugate
noncomputable section
namespace Gap
set_option maxHeartbeats 1600000
set_option linter.unusedVariables false
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A witness is a genuine unitary and a strictly interior point of the
segment from its table to the matrix with constant entries 1/card. -/
def Fails (ι : Type) [Fintype ι] [DecidableEq ι] : Prop :=
  ∃ (U : Mat ι) (t : ℝ), U*Uᴴ=1 ∧ Uᴴ*U=1 ∧ 0<t ∧ t<1 ∧
    ¬∃ V : Mat ι, V*Vᴴ=1 ∧ ∀ i j, ‖V i j‖^2 = (1-t)*‖U i j‖^2+t/count ι

lemma scale_exists (n1 : 1 ≤ count ι) : ∃ u h, Scale ι u h ∧ u ≤ 1/100000000 ∧ count ι^2*u ≤ 1/200000 := by
  let u := 1 / (100000000 * count ι^2)
  have g : 0 < count ι := by linarith
  have e : 0 < u := by dsimp [u]; positivity
  have su : u ≤ 1/100000000 := by dsimp [u]; exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  have sm : count ι^2*u ≤ 1/200000 := by
    dsimp [u]
    rw [← mul_div_assoc]
    apply (div_le_iff (by positivity)).mpr
    nlinarith
  exact ⟨u,u^2,⟨n1,e,by positivity,by linarith,le_rfl,by linarith⟩,su,sm⟩

variable {κ : Type} [Fintype κ] [LinearOrder κ]
open scoped Classical
def extendH (f : κ ↪ ι) (A : Mat κ) : Mat ι := Matrix.of fun i j =>
  if h : i ∈ Set.range f then
    if k : j ∈ Set.range f then A (Classical.choose h) (Classical.choose k) else 0
  else 0
lemma placed (f : κ ↪ ι) (A : Mat κ) : block (extendH f A) f = A := by
  ext i j
  have hi : f i ∈ Set.range f := ⟨i,rfl⟩
  have hj : f j ∈ Set.range f := ⟨j,rfl⟩
  simp only [block,extendH,of_apply,dif_pos hi,dif_pos hj,
    f.injective (Classical.choose_spec hi),f.injective (Classical.choose_spec hj)]
lemma ext_out (f : κ ↪ ι) (A : Mat κ) : ∀ i k, k ∉ Set.range f → extendH f A (f i) k = 0 := by
  intro i k hk
  have hi : f i ∈ Set.range f := ⟨i,rfl⟩
  simp only [extendH,of_apply,dif_pos hi,dif_neg hk]
lemma ext_template (f : κ ↪ ι) {A : Mat κ} (t : Template A) : Template (extendH f A) := by
  constructor
  · ext i j
    have g : ∀ k l, conj (A l k) = A k l := fun k l => congrArg (fun M : Mat κ => M k l) t.herm
    by_cases hi : i ∈ Set.range f <;> by_cases hj : j ∈ Set.range f <;>
      simp only [extendH,of_apply,hi,hj,dif_pos,dif_neg,dif_neg (not_false),conjTranspose_apply,Complex.star_def,g,map_zero]
  · intro i j
    by_cases hi : i ∈ Set.range f <;> by_cases hj : j ∈ Set.range f <;>
      simp only [extendH,of_apply,hi,hj,dif_pos,dif_neg,dif_neg (not_false),norm_zero,true_or]
    exact t.mag _ _
lemma excluded {H : Mat ι} {A : Mat κ} {u h ε : ℝ} (p : Scale ι u h)
    (t : Template H) (f : κ ↪ ι) (out : ∀ i k, k ∉ Set.range f → H (f i) k = 0)
    (r : block H f = A) (tol : 200*count ι^2*u^2 ≤ ε) (ban : ∀ G, Model G A u ε → False) :
    ∃ U : Mat ι, iso U ∧ left h H * U = (left h H)ᴴ ∧
      ¬∃ V, iso V ∧ mixes U V (weight ι u h) := by
  obtain ⟨M,a,b,c,d⟩ := src p t.herm t.b
  refine ⟨_,a,b,?_⟩
  rintro ⟨V,e,mx⟩
  obtain ⟨G,g⟩ := bridge p t f out a c d e mx tol
  rw [r] at g
  exact ban G g

lemma fail_of {H : Mat ι} {A : Mat κ} {u h ε : ℝ} (p : Scale ι u h)
    (t : Template H) (f : κ ↪ ι) (out : ∀ i k, k ∉ Set.range f → H (f i) k = 0)
    (r : block H f = A) (tol : 200*count ι^2*u^2 ≤ ε) (ban : ∀ G, Model G A u ε → False) : Fails ι := by
  obtain ⟨U,g,_,w⟩ := excluded p t f out r tol ban
  have a := p.u0
  have b := p.h0
  have c := p.n0
  exact ⟨U,weight ι u h,g,both g,by unfold weight; positivity,by linarith [p.w.2,p.nh],w⟩
end Gap
end
end

/-! ## 7. The five-index phase contradiction -/
section
open Matrix ComplexConjugate
noncomputable section
namespace Gap
set_option maxHeartbeats 1600000
set_option linter.unusedVariables false
variable {ι : Type} [Fintype ι] [DecidableEq ι]

open Complex
lemma four {v a b d : ℂ} {r : ℝ}
    (va : ‖v-I‖ ≤ r) (ab : ‖a-I‖ ≤ r) (bd : ‖b-I‖ ≤ r)
    (na : ‖a‖ = 1) (nb : ‖b‖ = 1) (nd : ‖d‖ = 1) (s : Bool) :
    |(v*(1+conj d+(if s then a else conj a)*conj b)).im -
       (I*(1+conj d+(if s then I else conj I)*conj I)).im| ≤ 5*r := by
  have h : ‖(if s then a else conj a) - (if s then I else conj I)‖ ≤ r := by
    split; exact ab; rwa [cnsub]
  have g := tprod h (show ‖conj b - conj I‖ ≤ r by rwa [cnsub])
    ((cn b).trans nb) (by split <;> simp [cn])
  have k := tprod va g (by rw [norm_mul,cn,nb,mul_one]; split; exact na; rwa [cn])
    Complex.norm_I
  rw [mul_add,mul_add,mul_add,mul_add,Complex.add_im,Complex.add_im,Complex.add_im,Complex.add_im]
  have l := (idiff _ _).trans va
  have m := (idiff _ _).trans (tprod va (show ‖conj d-conj d‖ ≤ 0 by simp)
    ((cn _).trans nd) Complex.norm_I)
  have n := (idiff _ _).trans k
  simp only [mul_one]
  exact abs_le.mpr (by constructor <;> linarith [abs_le.mp l,abs_le.mp m,abs_le.mp n])

lemma five_absurd {z b c x y w : ℂ} {u : ℝ}
    (pu : 0 < u) (su : u ≤ 1/1000000)
    (nz : ‖z‖ = 1) (nb : ‖b‖ = 1) (nc : ‖c‖ = 1)
    (nx : ‖x‖ = 1) (ny : ‖y‖ = 1) (nw : ‖w‖ = 1)
    (a : |x.im+y.im-u*z.im-2| ≤ u/100)
    (d : |-(y.im+w.im)-u*(z*c).im-(-2)| ≤ u/100)
    (e : |(x*(1+conj b+w*conj y)).im-2| ≤ u/100)
    (g : |(y*(1+conj c+conj w*conj x)).im-1| ≤ u/100)
    (j : |u*(z*(1+b+c)).im| ≤ u/100) : False := by
  have xi := abs_le.mp ((ib x).trans nx.le)
  have yi := abs_le.mp ((ib y).trans ny.le)
  have wi := abs_le.mp ((ib w).trans nw.le)
  have zi := abs_le.mp ((ib z).trans nz.le)
  have zci := abs_le.mp ((ib (z*c)).trans (by rw [norm_mul,nz,nc]; norm_num : ‖z*c‖ ≤ 1))
  have za : z.im ≤ 1/100 := by
    apply le_of_mul_le_mul_left _ pu; linarith [abs_le.mp a]
  have zb : -1/100 ≤ (z*c).im := by
    apply le_of_mul_le_mul_left _ pu; linarith [abs_le.mp d]
  have xa : ‖x-I‖ ≤ 1/500 := nearI nx (by norm_num)
    (by linarith only [su,abs_le.mp a, mul_le_mul_of_nonneg_left zi.1 pu.le,yi.2])
  have ya : ‖y-I‖ ≤ 1/500 := nearI ny (by norm_num)
    (by linarith only [su,abs_le.mp a, mul_le_mul_of_nonneg_left zi.1 pu.le,xi.2])
  have wa : ‖w-I‖ ≤ 1/500 := nearI nw (by norm_num)
    (by linarith only [su,abs_le.mp d, mul_le_mul_of_nonneg_left zci.2 pu.le,yi.2])
  have k := four xa wa ya nw ny nb true
  have l := four ya wa xa nw nx nc false
  have eb : (I*(1+conj b+I*conj I)).im = 2+b.re := by simp; ring
  have ec : (I*(1+conj c+conj I*conj I)).im = c.re := by simp
  simp only [Bool.true_eq, if_true, Bool.false_eq_true, if_false,eb,ec] at k l
  have bre : |b.re| ≤ 1/50 := abs_le.mpr (by constructor <;> linarith [abs_le.mp k,abs_le.mp e])
  have cre : 49/50 ≤ c.re := by linarith [abs_le.mp l,abs_le.mp g]
  have cc : ‖c-1‖ ≤ 1/5 := by
    have t := parts (c-1)
    simp only [sub_re,one_re,sub_im,one_im] at t
    nlinarith only [t,cre,parts c,nc]
  have zc := idiff (z*c) z
  have zz : ‖z*c-z‖ ≤ 1/5 := by rw [← mul_sub_one,norm_mul,nz,one_mul]; exact cc
  have ze : |z.im| ≤ 21/100 := abs_le.mpr (by constructor <;> linarith [abs_le.mp zc])
  have bi : 99/100 ≤ |b.im| := by
    nlinarith only [nb,bre,parts b,_root_.sq_abs b.im,abs_nonneg b.im,_root_.sq_abs b.re,abs_nonneg b.re]
  have zr : 97/100 ≤ |z.re| := by
    nlinarith only [nz,ze,parts z,_root_.sq_abs z.re,abs_nonneg z.re,_root_.sq_abs z.im,abs_nonneg z.im]
  have x1 : |(z*(1+b+c)).im| ≤ 1/100 := by
    rw [abs_mul,abs_of_pos pu] at j
    apply le_of_mul_le_mul_left _ pu; linarith
  have x2 : |(z*(1+b+1)).im - (z*(1+b+c)).im| ≤ 1/5 := by
    apply (idiff _ _).trans
    rw [← mul_sub,add_sub_add_left_eq_sub,norm_mul,nz,one_mul,norm_sub_rev]; exact cc
  have x3 := abs_le.mp x2
  simp only [mul_im,add_re,one_re,add_im,one_im] at x3 x1
  have small : |z.im*(1+b.re+1)| ≤ 63/100 := by
    rw [abs_mul]
    have h : |1+b.re+1| ≤ 3 := abs_le.mpr (by constructor <;> linarith [abs_le.mp bre])
    exact (mul_le_mul ze h (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have low : 97/100*(99/100) ≤ |z.re*b.im| := by
    rw [abs_mul]; exact mul_le_mul zr bi (by norm_num) (abs_nonneg _)
  rcases le_total 0 (z.re*b.im) with h|h
  · rw [_root_.abs_of_nonneg h] at low; linarith only [x3,low,abs_le.mp x1,abs_le.mp small]
  · rw [abs_of_nonpos h] at low; linarith only [x3,low,abs_le.mp x1,abs_le.mp small]
end Gap
end
end

/-! ## 8. The five-index template and gauge -/
section
open Matrix ComplexConjugate
noncomputable section
namespace Gap
set_option maxHeartbeats 1600000
set_option linter.unusedVariables false
variable {ι : Type} [Fintype ι] [DecidableEq ι]

open Complex
lemma sum5 (f : Fin 5 → ℝ) : ∑ k, f k = f 0 + f 1 + f 2 + f 3 + f 4 := by
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  change (f 0 + (f 1 + (f 2 + (f 3 + f 4)))) = _
  ring

def H5 : Mat (Fin 5) := !![0,0,1,1,1; 0,0,1,I,1; 1,1,0,I,I; 1,-I,-I,0,I; 1,1,-I,-I,0]
lemma th5 : Template H5 := by
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;> simp [vecHead,vecTail,H5, Matrix.conjTranspose_apply, Complex.star_def]
  · intro i j; fin_cases i <;> fin_cases j <;> simp [vecHead,vecTail,H5]

def turn (A : Mat ι) (d : ι → ℂ) : Mat ι := Matrix.of fun i j => d i*A i j*conj (d j)
lemma turn_ok {A B : Mat ι} {d : ι → ℂ} {u ε : ℝ} (m : Model A B u ε)
    (h : ∀ i, ‖d i‖=1) : Model (turn A d) B u ε := by
  constructor
  · intro i j
    simp only [turn,of_apply,_root_.map_mul,cyc,m.herm i j]; ring
  · intro i; simp [turn,m.diag]
  · intro i j ne
    simp only [turn,of_apply,norm_mul,cn,h,one_mul,mul_one,m.len i j ne]
  · intro i j ne
    have g : q (turn A d) i j = q A i j := by
      apply Finset.sum_congr rfl
      intro k _
      simp only [tri,turn,of_apply,_root_.map_mul,cyc]
      congr 1
      calc
        _ = A i j*A j k*conj (A i k)*(d i * conj (d i))*(d j*conj (d j))*(d k*conj (d k)) := by ring
        _ = _ := by simp only [unim (h _),mul_one]
    rw [g]; exact m.err i j ne

lemma raw5 {G : Mat (Fin 5)} {u : ℝ} (m : Model G H5 u (u/100)) (p : 0<u) (s : u≤1/1000000)
    (r02 : G 0 2=1) (r03 : G 0 3=1) (r04 : G 0 4=1) (r12 : G 1 2=1) : False := by
  let z := phase (G 0 1)
  have nz : ‖z‖=1 := phase_unit _
  have r01 : G 0 1 = (u:ℂ)*z := by
    have t := phase_mul (G 0 1)
    have g : ‖G 0 1‖=u := by simpa [H5] using m.len 0 1 (by decide)
    rw [g] at t; exact t.symm
  have nb : ‖G 1 3‖ = 1 := by simpa [H5] using m.len 1 3 (by decide)
  have nc : ‖G 1 4‖ = 1 := by simpa [H5] using m.len 1 4 (by decide)
  have nx : ‖G 2 3‖ = 1 := by simpa [H5] using m.len 2 3 (by decide)
  have ny : ‖G 2 4‖ = 1 := by simpa [H5] using m.len 2 4 (by decide)
  have nw : ‖G 3 4‖ = 1 := by simpa [H5] using m.len 3 4 (by decide)
  apply five_absurd p s nz nb nc nx ny nw
  · have t := m.err 0 2 (by decide)
    simp only [q,sum5,m.herm 0 2,m.herm 1 2,m.diag,r01,r02,r03,r04,r12] at t
    norm_num [tri,H5,vecHead,vecTail,Complex.mul_im,Complex.mul_re] at t ⊢
    convert t using 2; ring
  · have t := m.err 0 4 (by decide)
    simp only [q,sum5,m.herm 0 4,m.herm 1 4,m.herm 2 4,m.herm 3 4,m.diag,r01,r02,r03,r04,r12] at t
    norm_num [tri,H5,vecHead,vecTail,Complex.mul_im,Complex.mul_re] at t ⊢
    convert t using 2; ring
  · have t := m.err 2 3 (by decide)
    simp only [q,sum5,m.herm 0 2,m.herm 1 2,m.herm 0 3,m.herm 1 3,m.herm 2 3,m.diag,r01,r02,r03,r04,r12] at t
    norm_num [tri,H5,vecHead,vecTail,Complex.mul_im,Complex.mul_re] at t ⊢
    convert t using 2; ring
  · have t := m.err 2 4 (by decide)
    simp only [q,sum5,m.herm 0 2,m.herm 1 2,m.herm 0 4,m.herm 1 4,m.herm 2 4,m.herm 3 4,m.diag,r01,r02,r03,r04,r12] at t
    norm_num [tri,H5,vecHead,vecTail,Complex.mul_im,Complex.mul_re] at t ⊢
    convert t using 2; ring
  · have t := m.err 0 1 (by decide)
    simp only [q,sum5,m.herm 0 1,m.diag,r01,r02,r03,r04,r12] at t
    norm_num [tri,H5,vecHead,vecTail,Complex.mul_im,Complex.mul_re] at t ⊢
    convert t using 2; ring

theorem no5 {G : Mat (Fin 5)} {u : ℝ} (m : Model G H5 u (u/100)) (p : 0<u) (s : u≤1/1000000) : False := by
  let d : Fin 5 → ℂ := ![1, G 0 2*conj (G 1 2), G 0 2, G 0 3, G 0 4]
  have a : ‖G 0 2‖ = 1 := by simpa [H5] using m.len 0 2 (by decide)
  have b : ‖G 0 3‖ = 1 := by simpa [H5] using m.len 0 3 (by decide)
  have c : ‖G 0 4‖ = 1 := by simpa [H5] using m.len 0 4 (by decide)
  have r : ‖G 1 2‖ = 1 := by simpa [H5] using m.len 1 2 (by decide)
  have n : ∀ i, ‖d i‖=1 := by intro i; fin_cases i <;> simp [d,norm_mul,cn,a,b,c,r]
  apply raw5 (turn_ok m n) p s
  · simpa [turn,d] using unim a
  · simpa [turn,d] using unim b
  · simpa [turn,d] using unim c
  · change G 0 2 * conj (G 1 2) * G 1 2 * conj (G 0 2) = 1
    rw [mul_assoc (G 0 2),unim' r,mul_one,unim a]
end Gap
end
end

/-! ## 9. Failure in every order at least five -/
section
open Matrix ComplexConjugate
noncomputable section
namespace Gap
set_option maxHeartbeats 1600000
set_option linter.unusedVariables false
variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma Scale.cost {u h : ℝ} (p : Scale ι u h) : 200*count ι^2*u^2 ≤ u/100 := by
  linarith [mul_le_mul_of_nonneg_right p.small p.u0.le]

/-- The family for order n, including an explicit equation defining the Cayley witness. -/
theorem high_family {n : ℕ} (hn : 5 ≤ n) {u h : ℝ} (p : Scale (Fin n) u h) :
    let H := extendH (Fin.castLEEmb hn) H5
    ∃ U : Mat (Fin n), U*Uᴴ=1 ∧ left h H * U = (left h H)ᴴ ∧
      ¬∃ V, iso V ∧ mixes U V (weight (Fin n) u h) :=
  excluded p (ext_template _ th5) _ (ext_out _ _) (placed _ _) p.cost (fun _ m => no5 m p.u0 p.us)

/-- Failure of star-shapedness in every order n ≥ 5. -/
theorem failure_ge_five (n : ℕ) (hn : 5 ≤ n) : Fails (Fin n) := by
  have one : 1 ≤ count (Fin n) := by
    simp only [count,Fintype.card_fin]
    exact_mod_cast (by omega : 1 ≤ n)
  obtain ⟨u,h,p,_⟩ := scale_exists one
  exact fail_of p (ext_template (Fin.castLEEmb hn) th5) _ (ext_out _ _) (placed _ _) p.cost
    (fun _ m => no5 m p.u0 p.us)

theorem order_five : Fails (Fin 5) := failure_ge_five 5 le_rfl
end Gap
end
end

/-! ## 10. Unitary realization of the uniform mixing factor -/
section
open Matrix ComplexConjugate
noncomputable section
namespace Gap
set_option maxHeartbeats 1600000
set_option linter.unusedVariables false
variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable {u h : ℝ}

lemma unitRow (M : Mat ι) (e : iso M) (i : ι) : (∑ k, sq M i k) = 1 := by
  have g : (M*Mᴴ) i i = (1:Mat ι) i i := congrArg (fun X : Mat ι => X i i) e
  rw [rows,one_apply,if_pos rfl] at g
  simp only [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_sum] at g
  unfold sq; exact_mod_cast g

def noise (ι : Type) [Fintype ι] (l : ℝ) : ℂ :=
  ↑(-l/2) + (↑(Real.sqrt (l/count ι-(-l/2)^2)) : ℂ)*Complex.I
def smooth (ι : Type) [Fintype ι] [DecidableEq ι] (l : ℝ) : Mat ι :=
  Matrix.of fun i j => (if i=j then 1 else 0) + noise ι l

lemma scalar_noise {l : ℝ} (n : 0 < count ι) (l0 : 0 ≤ l) (b : count ι*l ≤ 4) :
    ‖noise ι l‖^2 = l/count ι ∧ (noise ι l).re = -l/2 := by
  have g : 0 ≤ l/count ι-(-l/2)^2 := by
    apply sub_nonneg.mpr
    apply (le_div_iff n).mpr
    linarith [mul_le_mul_of_nonneg_left b l0]
  rw [← parts]
  simp only [noise,Complex.add_re,Complex.add_im,Complex.mul_im,Complex.mul_re,
    Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,mul_one,zero_mul,sub_zero,add_zero,zero_add,Real.sq_sqrt g]
  constructor <;> ring

lemma smooth_ok {l : ℝ} (n : 0 < count ι) (l0 : 0 ≤ l) (b : count ι*l ≤ 4) :
    iso (smooth ι l) ∧ ∀ i j : ι, sq (smooth ι l) i j =
      (if i=j then 1-l else 0)+l/count ι := by
  let z := noise ι l
  have h : ‖z‖^2 = l/count ι := (scalar_noise n l0 b).1
  have h' : z.re = -l/2 := (scalar_noise n l0 b).2
  constructor
  · unfold iso; ext i j
    rw [rows]
    have g : ∀ k, smooth ι l i k * conj (smooth ι l j k) =
        (if i=k then (if j=k then 1 else 0) else 0) + (if i=k then conj z else 0)
        + (if j=k then z else 0) + z*conj z := by
      intro k
      dsimp only [smooth,of_apply,z]
      split_ifs <;> simp <;> ring_nf
    simp only [g,Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,if_true,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Complex.mul_conj,Complex.normSq_eq_norm_sq,
      h,one_apply]
    have ca : conj z+z=(-l:ℝ) := by
      apply Complex.ext <;> simp [h']
    have w : (Fintype.card ι : ℂ) * ((l/count ι : ℝ):ℂ) = l := by
      rw [← Complex.ofReal_natCast,←Complex.ofReal_mul]
      exact congrArg Complex.ofReal (mul_div_cancel₀ l n.ne')
    rw [add_assoc _ (conj z) z,ca,w,Complex.ofReal_neg,add_assoc]
    simp [eq_comm]
  · intro i j
    by_cases g : i=j
    · rw [sq,smooth,Matrix.of_apply,if_pos g,if_pos g]
      change ‖1+z‖^2 = _
      rw [←parts]
      simp only [Complex.add_re,Complex.add_im,Complex.one_re,Complex.one_im]
      linarith [parts z]
    · simp only [sq,smooth,Matrix.of_apply,if_neg g,zero_add]
      exact h
lemma product {U : Mat ι} (e : iso U) {l : ℝ} (n : 0 < count ι) (l0 : 0 ≤ l)
    (b : count ι*l ≤ 4) (i j : ι) :
    (∑ k, sq U i k*sq (smooth ι l) k j) = (1-l)*sq U i j+l/count ι := by
  simp only [(smooth_ok n l0 b).2, mul_add, mul_ite, mul_zero,Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ,if_true, ← Finset.sum_mul,unitRow U e i,one_mul]
  ring
end Gap
end
end

/-! ## 11. Oriented triangle expansions on a nine-cycle -/
section
open Matrix ComplexConjugate
noncomputable section
namespace Gap
set_option maxHeartbeats 1600000
set_option linter.unusedVariables false
variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev N := Fin 9
structure Arc where
  X : N → ℂ
  Y : N → ℂ
  Z : N → ℂ
  W : N → ℂ
  x : ∀ i, ‖X i‖=1
  y : ∀ i, ‖Y i‖=1
  z : ∀ i, ‖Z i‖=1
  w : ∀ i, ‖W i‖=1

namespace Arc
variable (v : Arc)
def a (j:N) := (v.X j*v.X (j+1)*conj (v.Y j)).im
def b (j:N) := (v.X j*v.Y (j+1)*conj (v.Z j)).im
def B (j:N) := (v.Y j*v.X (j+2)*conj (v.Z j)).im
def c (j:N) := (v.Z j*v.Z (j+3)*v.Z (j+6)).im
def d (j:N) := (v.X j*v.Z (j+1)*conj (v.W j)).im
def D (j:N) := (v.Z j*v.X (j+3)*conj (v.W j)).im
def e (j:N) := (v.Y j*v.Y (j+2)*conj (v.W j)).im
def f (j:N) := (v.W j*v.Y (j+4)*v.Z (j+6)).im
def F (j:N) := (v.W j*v.Z (j+4)*v.Y (j+7)).im
def g (j:N) := (v.X j*v.W (j+1)*v.W (j+5)).im
def Q1 (u : ℝ) (j:N) := v.a j+v.a (j+8)+v.b j+v.B (j+7)+u*(v.d j+v.D (j+6))+u^2*v.g j
def Q2 (u : ℝ) (j:N) := -v.a j+v.B j+v.b (j+8)+u*(v.e j+v.e (j+7)+v.f (j+5)+v.F (j+2))
def Q3 (u : ℝ) (j:N) := -v.b j-v.B j+v.c j+u*(v.D j+v.d (j+8)+v.f (j+3)+v.F (j+5))
def Q4 (u : ℝ) (j:N) := -u*(v.d j+v.D j+v.e j)+u*(v.f j+v.F j)+u^2*(v.g (j+8)+v.g (j+4))

structure Fits (G : Mat N) (u : ℝ) : Prop where
  h : ∀ i j, G j i=conj (G i j)
  d : ∀ i, G i i=0
  x : ∀ j, G j (j+1)=v.X j
  y : ∀ j, G j (j+2)=v.Y j
  z : ∀ j, G j (j+3)=v.Z j
  w : ∀ j, G j (j+4)=(u:ℂ)*v.W j

structure Tests (u : ℝ) : Prop where
  q1 : ∀ j, |v.Q1 u j-4| ≤ u/1000
  q2 : ∀ j, |v.Q2 u j-1| ≤ u/1000
  q3 : ∀ j, |v.Q3 u j-(-2)| ≤ u/1000
  q4 : ∀ j, |v.Q4 u j| ≤ u/1000

lemma sum9 (f : Fin 9 → ℝ) : ∑ k, f k = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  change (f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + f 8)))))))) = _
  ring

lemma rotate (G : Mat N) (j r : N) : q G j (j+r) =
    ∑ k : N, tri (G j (j+r)) (G (j+r) (j+k)) (G j (j+k)) :=
  (Equiv.sum_comp (Equiv.addLeft j) (fun k => tri (G j (j+r)) (G (j+r) k) (G j k))).symm

lemma alg1 {G : Mat N} {u : ℝ} (w : v.Fits G u) (j : N) : q G j (j+1) = v.Q1 u j := by
  rw [rotate G j 1,sum9]
  have h01 : G j (j+1) = v.X j := by
    exact w.x j
  have h02 : G j (j+2) = v.Y j := by
    exact w.y j
  have h03 : G j (j+3) = v.Z j := by
    exact w.z j
  have h04 : G j (j+4) = (u:ℂ)*v.W j := by
    exact w.w j
  have h05 : G j (j+5) = conj ((u:ℂ)*v.W (j+5)) := by
    rw [w.h (j+5) j]; apply congrArg (conj : ℂ → ℂ); simpa only [add_assoc,show (5+4:N)=0 by decide,add_zero] using w.w (j+5)
  have h06 : G j (j+6) = conj (v.Z (j+6)) := by
    rw [w.h (j+6) j]; apply congrArg (conj : ℂ → ℂ); simpa only [add_assoc,show (6+3:N)=0 by decide,add_zero] using w.z (j+6)
  have h07 : G j (j+7) = conj (v.Y (j+7)) := by
    rw [w.h (j+7) j]; apply congrArg (conj : ℂ → ℂ); simpa only [add_assoc,show (7+2:N)=0 by decide,add_zero] using w.y (j+7)
  have h08 : G j (j+8) = conj (v.X (j+8)) := by
    rw [w.h (j+8) j]; apply congrArg (conj : ℂ → ℂ); simpa only [add_assoc,show (8+1:N)=0 by decide,add_zero] using w.x (j+8)
  have h10 : G (j+1) j = conj (v.X j) := by
    rw [w.h j (j+1)]; apply congrArg (conj : ℂ → ℂ); exact w.x j
  have h12 : G (j+1) (j+2) = v.X (j+1) := by
    simpa only [add_assoc,show (1+1:N)=2 by decide,add_zero] using w.x (j+1)
  have h13 : G (j+1) (j+3) = v.Y (j+1) := by
    simpa only [add_assoc,show (1+2:N)=3 by decide,add_zero] using w.y (j+1)
  have h14 : G (j+1) (j+4) = v.Z (j+1) := by
    simpa only [add_assoc,show (1+3:N)=4 by decide,add_zero] using w.z (j+1)
  have h15 : G (j+1) (j+5) = (u:ℂ)*v.W (j+1) := by
    simpa only [add_assoc,show (1+4:N)=5 by decide,add_zero] using w.w (j+1)
  have h16 : G (j+1) (j+6) = conj ((u:ℂ)*v.W (j+6)) := by
    rw [w.h (j+6) (j+1)]; apply congrArg (conj : ℂ → ℂ); simpa only [add_assoc,show (6+4:N)=1 by decide,add_zero] using w.w (j+6)
  have h17 : G (j+1) (j+7) = conj (v.Z (j+7)) := by
    rw [w.h (j+7) (j+1)]; apply congrArg (conj : ℂ → ℂ); simpa only [add_assoc,show (7+3:N)=1 by decide,add_zero] using w.z (j+7)
  have h18 : G (j+1) (j+8) = conj (v.Y (j+8)) := by
    rw [w.h (j+8) (j+1)]; apply congrArg (conj : ℂ → ℂ); simpa only [add_assoc,show (8+2:N)=1 by decide,add_zero] using w.y (j+8)
  simp only [add_zero, w.d,h01,h02,h03,h04,h05,h06,h07,h08,h10,h12,h13,h14,h15,h16,h17,h18]
  simp only [Q1,a,b,B,c,d,D,e,f,F,g,tri,add_assoc,
    show (1+1:N)=2 by decide,
    show (1+2:N)=3 by decide,
    show (1+3:N)=4 by decide,
    show (1+4:N)=5 by decide,
    show (1+5:N)=6 by decide,
    show (1+6:N)=7 by decide,
    show (1+7:N)=8 by decide,
    show (2+1:N)=3 by decide,
    show (2+2:N)=4 by decide,
    show (2+3:N)=5 by decide,
    show (2+4:N)=6 by decide,
    show (2+5:N)=7 by decide,
    show (2+6:N)=8 by decide,
    show (2+7:N)=0 by decide,
    show (3+1:N)=4 by decide,
    show (3+2:N)=5 by decide,
    show (3+3:N)=6 by decide,
    show (3+4:N)=7 by decide,
    show (3+5:N)=8 by decide,
    show (3+6:N)=0 by decide,
    show (3+7:N)=1 by decide,
    show (4+1:N)=5 by decide,
    show (4+2:N)=6 by decide,
    show (4+3:N)=7 by decide,
    show (4+4:N)=8 by decide,
    show (4+5:N)=0 by decide,
    show (4+6:N)=1 by decide,
    show (4+7:N)=2 by decide,
    show (5+1:N)=6 by decide,
    show (5+2:N)=7 by decide,
    show (5+3:N)=8 by decide,
    show (5+4:N)=0 by decide,
    show (5+5:N)=1 by decide,
    show (5+6:N)=2 by decide,
    show (5+7:N)=3 by decide,
    show (6+1:N)=7 by decide,
    show (6+2:N)=8 by decide,
    show (6+3:N)=0 by decide,
    show (6+4:N)=1 by decide,
    show (6+5:N)=2 by decide,
    show (6+6:N)=3 by decide,
    show (6+7:N)=4 by decide,
    show (7+1:N)=8 by decide,
    show (7+2:N)=0 by decide,
    show (7+3:N)=1 by decide,
    show (7+4:N)=2 by decide,
    show (7+5:N)=3 by decide,
    show (7+6:N)=4 by decide,
    show (7+7:N)=5 by decide,
    show (8+1:N)=0 by decide,
    show (8+2:N)=1 by decide,
    show (8+3:N)=2 by decide,
    show (8+4:N)=3 by decide,
    show (8+5:N)=4 by decide,
    show (8+6:N)=5 by decide,
    show (8+7:N)=6 by decide,add_zero]
  simp only [Complex.mul_im, Complex.mul_re,Complex.conj_re,Complex.conj_im, Complex.ofReal_re,Complex.ofReal_im, Complex.zero_im, Complex.zero_re]
  ring

lemma alg2 {G : Mat N} {u : ℝ} (w : v.Fits G u) (j : N) : q G j (j+2) = v.Q2 u j := by
  rw [rotate G j 2,sum9]
  have h01 : G j (j+1) = v.X j := by
    exact w.x j
  have h02 : G j (j+2) = v.Y j := by
    exact w.y j
  have h03 : G j (j+3) = v.Z j := by
    exact w.z j
  have h04 : G j (j+4) = (u:ℂ)*v.W j := by
    exact w.w j
  have h05 : G j (j+5) = conj ((u:ℂ)*v.W (j+5)) := by
    rw [w.h (j+5) j]; apply congrArg (conj : ℂ → ℂ); simpa only [add_assoc,show (5+4:N)=0 by decide,add_zero] using w.w (j+5)
  have h06 : G j (j+6) = conj (v.Z (j+6)) := by
    rw [w.h (j+6) j]; apply congrArg (conj : ℂ → ℂ); simpa only [add_assoc,show (6+3:N)=0 by decide,add_zero] using w.z (j+6)
  have h07 : G j (j+7) = conj (v.Y (j+7)) := by
    rw [w.h (j+7) j]; apply congrArg (conj : ℂ → ℂ); simpa only [add_assoc,show (7+2:N)=0 by decide,add_zero] using w.y (j+7)
  have h08 : G j (j+8) = conj (v.X (j+8)) := by
    rw [w.h (j+8) j]; apply congrArg (conj : ℂ → ℂ); simpa only [add_assoc,show (8+1:N)=0 by decide,add_zero] using w.x (j+8)
  have h20 : G (j+2) j = conj (v.Y j) := by
    rw [w.h j (j+2)]; apply congrArg (conj : ℂ → ℂ); exact w.y j
  have h21 : G (j+2) (j+1) = conj (v.X (j+1)) := by
    rw [w.h (j+1) (j+2)]; apply congrArg (conj : ℂ → ℂ); simpa only [add_assoc,show (1+1:N)=2 by decide,add_zero] using w.x (j+1)
  have h23 : G (j+2) (j+3) = v.X (j+2) := by
    simpa only [add_assoc,show (2+1:N)=3 by decide,add_zero] using w.x (j+2)
  have h24 : G (j+2) (j+4) = v.Y (j+2) := by
    simpa only [add_assoc,show (2+2:N)=4 by decide,add_zero] using w.y (j+2)
  have h25 : G (j+2) (j+5) = v.Z (j+2) := by
    simpa only [add_assoc,show (2+3:N)=5 by decide,add_zero] using w.z (j+2)
  have h26 : G (j+2) (j+6) = (u:ℂ)*v.W (j+2) := by
    simpa only [add_assoc,show (2+4:N)=6 by decide,add_zero] using w.w (j+2)
  have h27 : G (j+2) (j+7) = conj ((u:ℂ)*v.W (j+7)) := by
    rw [w.h (j+7) (j+2)]; apply congrArg (conj : ℂ → ℂ); simpa only [add_assoc,show (7+4:N)=2 by decide,add_zero] using w.w (j+7)
  have h28 : G (j+2) (j+8) = conj (v.Z (j+8)) := by
    rw [w.h (j+8) (j+2)]; apply congrArg (conj : ℂ → ℂ); simpa only [add_assoc,show (8+3:N)=2 by decide,add_zero] using w.z (j+8)
  simp only [add_zero, w.d,h01,h02,h03,h04,h05,h06,h07,h08,h20,h21,h23,h24,h25,h26,h27,h28]
  simp only [Q2,a,b,B,c,d,D,e,f,F,g,tri,add_assoc,
    show (1+1:N)=2 by decide,
    show (1+2:N)=3 by decide,
    show (1+3:N)=4 by decide,
    show (1+4:N)=5 by decide,
    show (1+5:N)=6 by decide,
    show (1+6:N)=7 by decide,
    show (1+7:N)=8 by decide,
    show (2+1:N)=3 by decide,
    show (2+2:N)=4 by decide,
    show (2+3:N)=5 by decide,
    show (2+4:N)=6 by decide,
    show (2+5:N)=7 by decide,
    show (2+6:N)=8 by decide,
    show (2+7:N)=0 by decide,
    show (3+1:N)=4 by decide,
    show (3+2:N)=5 by decide,
    show (3+3:N)=6 by decide,
    show (3+4:N)=7 by decide,
    show (3+5:N)=8 by decide,
    show (3+6:N)=0 by decide,
    show (3+7:N)=1 by decide,
    show (4+1:N)=5 by decide,
    show (4+2:N)=6 by decide,
    show (4+3:N)=7 by decide,
    show (4+4:N)=8 by decide,
    show (4+5:N)=0 by decide,
    show (4+6:N)=1 by decide,
    show (4+7:N)=2 by decide,
    show (5+1:N)=6 by decide,
    show (5+2:N)=7 by decide,
    show (5+3:N)=8 by decide,
    show (5+4:N)=0 by decide,
    show (5+5:N)=1 by decide,
    show (5+6:N)=2 by decide,
    show (5+7:N)=3 by decide,
    show (6+1:N)=7 by decide,
    show (6+2:N)=8 by decide,
    show (6+3:N)=0 by decide,
    show (6+4:N)=1 by decide,
    show (6+5:N)=2 by decide,
    show (6+6:N)=3 by decide,
    show (6+7:N)=4 by decide,
    show (7+1:N)=8 by decide,
    show (7+2:N)=0 by decide,
    show (7+3:N)=1 by decide,
    show (7+4:N)=2 by decide,
    show (7+5:N)=3 by decide,
    show (7+6:N)=4 by decide,
    show (7+7:N)=5 by decide,
    show (8+1:N)=0 by decide,
    show (8+2:N)=1 by decide,
    show (8+3:N)=2 by decide,
    show (8+4:N)=3 by decide,
    show (8+5:N)=4 by decide,
    show (8+6:N)=5 by decide,
    show (8+7:N)=6 by decide,add_zero]
  simp only [Complex.mul_im, Complex.mul_re,Complex.conj_re,Complex.conj_im, Complex.ofReal_re,Complex.ofReal_im, Complex.zero_im, Complex.zero_re]
  ring

lemma alg3 {G : Mat N} {u : ℝ} (w : v.Fits G u) (j : N) : q G j (j+3) = v.Q3 u j := by
  rw [rotate G j 3,sum9]
  have h01 : G j (j+1) = v.X j := by
    exact w.x j
  have h02 : G j (j+2) = v.Y j := by
    exact w.y j
  have h03 : G j (j+3) = v.Z j := by
    exact w.z j
  have h04 : G j (j+4) = (u:ℂ)*v.W j := by
    exact w.w j
  have h05 : G j (j+5) = conj ((u:ℂ)*v.W (j+5)) := by
    rw [w.h (j+5) j]; apply congrArg (conj : ℂ → ℂ); simpa only [add_assoc,show (5+4:N)=0 by decide,add_zero] using w.w (j+5)
  have h06 : G j (j+6) = conj (v.Z (j+6)) := by
    rw [w.h (j+6) j]; apply congrArg (conj : ℂ → ℂ); simpa only [add_assoc,show (6+3:N)=0 by decide,add_zero] using w.z (j+6)
  have h07 : G j (j+7) = conj (v.Y (j+7)) := by
    rw [w.h (j+7) j]; apply congrArg (conj : ℂ → ℂ); simpa only [add_assoc,show (7+2:N)=0 by decide,add_zero] using w.y (j+7)
  have h08 : G j (j+8) = conj (v.X (j+8)) := by
    rw [w.h (j+8) j]; apply congrArg (conj : ℂ → ℂ); simpa only [add_assoc,show (8+1:N)=0 by decide,add_zero] using w.x (j+8)
  have h30 : G (j+3) j = conj (v.Z j) := by
    rw [w.h j (j+3)]; apply congrArg (conj : ℂ → ℂ); exact w.z j
  have h31 : G (j+3) (j+1) = conj (v.Y (j+1)) := by
    rw [w.h (j+1) (j+3)]; apply congrArg (conj : ℂ → ℂ); simpa only [add_assoc,show (1+2:N)=3 by decide,add_zero] using w.y (j+1)
  have h32 : G (j+3) (j+2) = conj (v.X (j+2)) := by
    rw [w.h (j+2) (j+3)]; apply congrArg (conj : ℂ → ℂ); simpa only [add_assoc,show (2+1:N)=3 by decide,add_zero] using w.x (j+2)
  have h34 : G (j+3) (j+4) = v.X (j+3) := by
    simpa only [add_assoc,show (3+1:N)=4 by decide,add_zero] using w.x (j+3)
  have h35 : G (j+3) (j+5) = v.Y (j+3) := by
    simpa only [add_assoc,show (3+2:N)=5 by decide,add_zero] using w.y (j+3)
  have h36 : G (j+3) (j+6) = v.Z (j+3) := by
    simpa only [add_assoc,show (3+3:N)=6 by decide,add_zero] using w.z (j+3)
  have h37 : G (j+3) (j+7) = (u:ℂ)*v.W (j+3) := by
    simpa only [add_assoc,show (3+4:N)=7 by decide,add_zero] using w.w (j+3)
  have h38 : G (j+3) (j+8) = conj ((u:ℂ)*v.W (j+8)) := by
    rw [w.h (j+8) (j+3)]; apply congrArg (conj : ℂ → ℂ); simpa only [add_assoc,show (8+4:N)=3 by decide,add_zero] using w.w (j+8)
  simp only [add_zero, w.d,h01,h02,h03,h04,h05,h06,h07,h08,h30,h31,h32,h34,h35,h36,h37,h38]
  simp only [Q3,a,b,B,c,d,D,e,f,F,g,tri,add_assoc,
    show (1+1:N)=2 by decide,
    show (1+2:N)=3 by decide,
    show (1+3:N)=4 by decide,
    show (1+4:N)=5 by decide,
    show (1+5:N)=6 by decide,
    show (1+6:N)=7 by decide,
    show (1+7:N)=8 by decide,
    show (2+1:N)=3 by decide,
    show (2+2:N)=4 by decide,
    show (2+3:N)=5 by decide,
    show (2+4:N)=6 by decide,
    show (2+5:N)=7 by decide,
    show (2+6:N)=8 by decide,
    show (2+7:N)=0 by decide,
    show (3+1:N)=4 by decide,
    show (3+2:N)=5 by decide,
    show (3+3:N)=6 by decide,
    show (3+4:N)=7 by decide,
    show (3+5:N)=8 by decide,
    show (3+6:N)=0 by decide,
    show (3+7:N)=1 by decide,
    show (4+1:N)=5 by decide,
    show (4+2:N)=6 by decide,
    show (4+3:N)=7 by decide,
    show (4+4:N)=8 by decide,
    show (4+5:N)=0 by decide,
    show (4+6:N)=1 by decide,
    show (4+7:N)=2 by decide,
    show (5+1:N)=6 by decide,
    show (5+2:N)=7 by decide,
    show (5+3:N)=8 by decide,
    show (5+4:N)=0 by decide,
    show (5+5:N)=1 by decide,
    show (5+6:N)=2 by decide,
    show (5+7:N)=3 by decide,
    show (6+1:N)=7 by decide,
    show (6+2:N)=8 by decide,
    show (6+3:N)=0 by decide,
    show (6+4:N)=1 by decide,
    show (6+5:N)=2 by decide,
    show (6+6:N)=3 by decide,
    show (6+7:N)=4 by decide,
    show (7+1:N)=8 by decide,
    show (7+2:N)=0 by decide,
    show (7+3:N)=1 by decide,
    show (7+4:N)=2 by decide,
    show (7+5:N)=3 by decide,
    show (7+6:N)=4 by decide,
    show (7+7:N)=5 by decide,
    show (8+1:N)=0 by decide,
    show (8+2:N)=1 by decide,
    show (8+3:N)=2 by decide,
    show (8+4:N)=3 by decide,
    show (8+5:N)=4 by decide,
    show (8+6:N)=5 by decide,
    show (8+7:N)=6 by decide,add_zero]
  simp only [Complex.mul_im, Complex.mul_re,Complex.conj_re,Complex.conj_im, Complex.ofReal_re,Complex.ofReal_im, Complex.zero_im, Complex.zero_re]
  ring

lemma alg4 {G : Mat N} {u : ℝ} (w : v.Fits G u) (j : N) : q G j (j+4) = v.Q4 u j := by
  rw [rotate G j 4,sum9]
  have h01 : G j (j+1) = v.X j := by
    exact w.x j
  have h02 : G j (j+2) = v.Y j := by
    exact w.y j
  have h03 : G j (j+3) = v.Z j := by
    exact w.z j
  have h04 : G j (j+4) = (u:ℂ)*v.W j := by
    exact w.w j
  have h05 : G j (j+5) = conj ((u:ℂ)*v.W (j+5)) := by
    rw [w.h (j+5) j]; apply congrArg (conj : ℂ → ℂ); simpa only [add_assoc,show (5+4:N)=0 by decide,add_zero] using w.w (j+5)
  have h06 : G j (j+6) = conj (v.Z (j+6)) := by
    rw [w.h (j+6) j]; apply congrArg (conj : ℂ → ℂ); simpa only [add_assoc,show (6+3:N)=0 by decide,add_zero] using w.z (j+6)
  have h07 : G j (j+7) = conj (v.Y (j+7)) := by
    rw [w.h (j+7) j]; apply congrArg (conj : ℂ → ℂ); simpa only [add_assoc,show (7+2:N)=0 by decide,add_zero] using w.y (j+7)
  have h08 : G j (j+8) = conj (v.X (j+8)) := by
    rw [w.h (j+8) j]; apply congrArg (conj : ℂ → ℂ); simpa only [add_assoc,show (8+1:N)=0 by decide,add_zero] using w.x (j+8)
  have h40 : G (j+4) j = conj ((u:ℂ)*v.W j) := by
    rw [w.h j (j+4)]; apply congrArg (conj : ℂ → ℂ); exact w.w j
  have h41 : G (j+4) (j+1) = conj (v.Z (j+1)) := by
    rw [w.h (j+1) (j+4)]; apply congrArg (conj : ℂ → ℂ); simpa only [add_assoc,show (1+3:N)=4 by decide,add_zero] using w.z (j+1)
  have h42 : G (j+4) (j+2) = conj (v.Y (j+2)) := by
    rw [w.h (j+2) (j+4)]; apply congrArg (conj : ℂ → ℂ); simpa only [add_assoc,show (2+2:N)=4 by decide,add_zero] using w.y (j+2)
  have h43 : G (j+4) (j+3) = conj (v.X (j+3)) := by
    rw [w.h (j+3) (j+4)]; apply congrArg (conj : ℂ → ℂ); simpa only [add_assoc,show (3+1:N)=4 by decide,add_zero] using w.x (j+3)
  have h45 : G (j+4) (j+5) = v.X (j+4) := by
    simpa only [add_assoc,show (4+1:N)=5 by decide,add_zero] using w.x (j+4)
  have h46 : G (j+4) (j+6) = v.Y (j+4) := by
    simpa only [add_assoc,show (4+2:N)=6 by decide,add_zero] using w.y (j+4)
  have h47 : G (j+4) (j+7) = v.Z (j+4) := by
    simpa only [add_assoc,show (4+3:N)=7 by decide,add_zero] using w.z (j+4)
  have h48 : G (j+4) (j+8) = (u:ℂ)*v.W (j+4) := by
    simpa only [add_assoc,show (4+4:N)=8 by decide,add_zero] using w.w (j+4)
  simp only [add_zero, w.d,h01,h02,h03,h04,h05,h06,h07,h08,h40,h41,h42,h43,h45,h46,h47,h48]
  simp only [Q4,a,b,B,c,d,D,e,f,F,g,tri,add_assoc,
    show (1+1:N)=2 by decide,
    show (1+2:N)=3 by decide,
    show (1+3:N)=4 by decide,
    show (1+4:N)=5 by decide,
    show (1+5:N)=6 by decide,
    show (1+6:N)=7 by decide,
    show (1+7:N)=8 by decide,
    show (2+1:N)=3 by decide,
    show (2+2:N)=4 by decide,
    show (2+3:N)=5 by decide,
    show (2+4:N)=6 by decide,
    show (2+5:N)=7 by decide,
    show (2+6:N)=8 by decide,
    show (2+7:N)=0 by decide,
    show (3+1:N)=4 by decide,
    show (3+2:N)=5 by decide,
    show (3+3:N)=6 by decide,
    show (3+4:N)=7 by decide,
    show (3+5:N)=8 by decide,
    show (3+6:N)=0 by decide,
    show (3+7:N)=1 by decide,
    show (4+1:N)=5 by decide,
    show (4+2:N)=6 by decide,
    show (4+3:N)=7 by decide,
    show (4+4:N)=8 by decide,
    show (4+5:N)=0 by decide,
    show (4+6:N)=1 by decide,
    show (4+7:N)=2 by decide,
    show (5+1:N)=6 by decide,
    show (5+2:N)=7 by decide,
    show (5+3:N)=8 by decide,
    show (5+4:N)=0 by decide,
    show (5+5:N)=1 by decide,
    show (5+6:N)=2 by decide,
    show (5+7:N)=3 by decide,
    show (6+1:N)=7 by decide,
    show (6+2:N)=8 by decide,
    show (6+3:N)=0 by decide,
    show (6+4:N)=1 by decide,
    show (6+5:N)=2 by decide,
    show (6+6:N)=3 by decide,
    show (6+7:N)=4 by decide,
    show (7+1:N)=8 by decide,
    show (7+2:N)=0 by decide,
    show (7+3:N)=1 by decide,
    show (7+4:N)=2 by decide,
    show (7+5:N)=3 by decide,
    show (7+6:N)=4 by decide,
    show (7+7:N)=5 by decide,
    show (8+1:N)=0 by decide,
    show (8+2:N)=1 by decide,
    show (8+3:N)=2 by decide,
    show (8+4:N)=3 by decide,
    show (8+5:N)=4 by decide,
    show (8+6:N)=5 by decide,
    show (8+7:N)=6 by decide,add_zero]
  simp only [Complex.mul_im, Complex.mul_re,Complex.conj_re,Complex.conj_im, Complex.ofReal_re,Complex.ofReal_im, Complex.zero_im, Complex.zero_re]
  ring
end Arc
end Gap
end
end

/-! ## 12. Saturation of the strong edges -/
section
open Matrix ComplexConjugate
noncomputable section
namespace Gap
set_option maxHeartbeats 1600000
set_option linter.unusedVariables false
variable {ι : Type} [Fintype ι] [DecidableEq ι]

namespace Arc
variable (v : Arc) {u : ℝ}

lemma bounda (j:N) : |v.a j| ≤ 1 := by
  unfold a
  exact (ib _).trans (by rw [norm_mul,norm_mul]; simp only [cn,v.x,v.y,v.z,v.w,mul_one,le_refl])
lemma boundb (j:N) : |v.b j| ≤ 1 := by
  unfold b
  exact (ib _).trans (by rw [norm_mul,norm_mul]; simp only [cn,v.x,v.y,v.z,v.w,mul_one,le_refl])
lemma boundB (j:N) : |v.B j| ≤ 1 := by
  unfold B
  exact (ib _).trans (by rw [norm_mul,norm_mul]; simp only [cn,v.x,v.y,v.z,v.w,mul_one,le_refl])
lemma boundc (j:N) : |v.c j| ≤ 1 := by
  unfold c
  exact (ib _).trans (by rw [norm_mul,norm_mul]; simp only [cn,v.x,v.y,v.z,v.w,mul_one,le_refl])
lemma boundd (j:N) : |v.d j| ≤ 1 := by
  unfold d
  exact (ib _).trans (by rw [norm_mul,norm_mul]; simp only [cn,v.x,v.y,v.z,v.w,mul_one,le_refl])
lemma boundD (j:N) : |v.D j| ≤ 1 := by
  unfold D
  exact (ib _).trans (by rw [norm_mul,norm_mul]; simp only [cn,v.x,v.y,v.z,v.w,mul_one,le_refl])
lemma bounde (j:N) : |v.e j| ≤ 1 := by
  unfold e
  exact (ib _).trans (by rw [norm_mul,norm_mul]; simp only [cn,v.x,v.y,v.z,v.w,mul_one,le_refl])
lemma boundF (j:N) : |v.F j| ≤ 1 := by
  unfold F
  exact (ib _).trans (by rw [norm_mul,norm_mul]; simp only [cn,v.x,v.y,v.z,v.w,mul_one,le_refl])
lemma boundf (j:N) : |v.f j| ≤ 1 := by
  unfold f
  exact (ib _).trans (by rw [norm_mul,norm_mul]; simp only [cn,v.x,v.y,v.z,v.w,mul_one,le_refl])
lemma boundg (j:N) : |v.g j| ≤ 1 := by
  unfold g
  exact (ib _).trans (by rw [norm_mul,norm_mul]; simp only [cn,v.x,v.y,v.z,v.w,mul_one,le_refl])

lemma sat (h : v.Tests u) (u0 : 0<u) (u1 : u≤1/100000000) (j:N) :
    1-3*u ≤ v.a j ∧ 1-3*u ≤ v.b j ∧ 1-3*u ≤ v.B j := by
  have all : ∀ i, 4-3*u ≤ v.a i+v.a (i+8)+v.b i+v.B (i+7) := by
    intro i
    have z := (abs_le.mp (h.q1 i)).1
    unfold Q1 at z
    have t := mul_le_mul_of_nonneg_left
      (add_le_add (abs_le.mp (v.boundd i)).2 (abs_le.mp (v.boundD (i+6))).2) u0.le
    have r := mul_le_mul_of_nonneg_left (abs_le.mp (v.boundg i)).2 (sq_nonneg u)
    linarith only [z,t,r,mul_le_mul_of_nonneg_left u1 u0.le,u0]
  have w := all (j+2)
  rw [add_assoc j 2 7, show (2+7:N)=0 by decide,add_zero] at w
  exact ⟨by linarith only [all j,abs_le.mp (v.bounda (j+8)),abs_le.mp (v.boundb j),abs_le.mp (v.boundB (j+7))],
    by linarith only [all j,abs_le.mp (v.bounda (j+8)),abs_le.mp (v.bounda j),abs_le.mp (v.boundB (j+7))],
    by linarith only [w,abs_le.mp (v.bounda (j+2)),abs_le.mp (v.bounda (j+2+8)),abs_le.mp (v.boundb (j+2))]⟩

lemma q3small (h : v.Tests u) (u0 : 0<u) (u1 : u≤1/100000000) (j:N) : |v.c j| ≤ 11*u := by
  have x := abs_le.mp (h.q3 j)
  unfold Q3 at x
  have y := v.sat h u0 u1 j
  have d : |v.D j+v.d (j+8)+v.f (j+3)+v.F (j+5)| ≤ 4 := by
    apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp (v.boundD j),abs_le.mp (v.boundd (j+8)),
      abs_le.mp (v.boundf (j+3)),abs_le.mp (v.boundF (j+5))]
  have r := (mul_le_mul_of_nonneg_left d u0.le)
  rw [← abs_of_pos u0,← abs_mul,abs_of_pos u0] at r
  apply abs_le.mpr
  constructor <;> linarith only [x,y,abs_le.mp r,abs_le.mp (v.boundb j),abs_le.mp (v.boundB j),u0]

lemma follow {x y : ℂ} (a : ‖x‖=1) (b : ‖y‖=1)
    (sat : 1-3*u ≤ (x*conj y).im) (us : u≤1/100000000) :
    ‖y-(-Complex.I*x)‖ ≤ 1/1000 := by
  have q := nearI (z:=x*conj y) (a:=1/1000) (by rw [norm_mul,cn,a,b,one_mul])
    (by norm_num) (by linarith)
  have e : y-(-Complex.I*x) = Complex.I*((x*conj y-Complex.I)*y) := by
    rw [sub_mul,mul_assoc,unim' b,mul_one,mul_sub,← mul_assoc Complex.I Complex.I,
      Complex.I_mul_I]; ring
  rwa [e,norm_mul,Complex.norm_I,one_mul,norm_mul,b,mul_one]

def X2 (j:N) := v.X j*v.X (j+1)
def X3 (j:N) := v.X2 j * v.X (j+2)
def X4 (j:N) := v.X3 j * v.X (j+3)
def X5 (j:N) := v.X2 (j+4)*v.X3 (j+6)
def t (j:N) := -v.X4 j*conj (v.W j)
def k (j:N) := Complex.I*v.W j*v.X5 j

lemma ny (h : v.Tests u) (u0 : 0<u) (us : u≤1/100000000) (j:N) :
    ‖v.Y j-(-Complex.I*v.X2 j)‖ ≤ 1/1000 :=
  follow (by rw [X2,norm_mul,v.x,v.x,mul_one]) (v.y _) (v.sat h u0 us j).1 us

lemma nz (h : v.Tests u) (u0 : 0<u) (us : u≤1/100000000) (j:N) :
    ‖v.Z j-(-v.X3 j)‖ ≤ 2/1000 := by
  have r := follow (x:=v.X j*v.Y (j+1)) (by rw [norm_mul,v.x,v.y,mul_one])
    (v.z j) (v.sat h u0 us j).2.1 us
  have ea : -v.X3 j = -Complex.I*(v.X j*(-Complex.I*v.X2 (j+1))) := by
    simp only [X3,X2,add_assoc,show (1+1:N)=2 by decide]
    linear_combination -(v.X j*v.X (j+1)*v.X (j+2))*Complex.I_mul_I
  rw [ea,show (2:ℝ)/1000=1/1000+1/1000 by norm_num]
  apply trn r
  rw [←mul_sub,←mul_sub,norm_mul,norm_neg,Complex.norm_I,one_mul,norm_mul,v.x,one_mul]
  exact v.ny h u0 us _

lemma nt (j:N) : ‖v.t j‖=1 := by
  simp only [t,X4,X3,X2,norm_neg,norm_mul,cn,v.x,v.w,mul_one]
lemma nk (j:N) : ‖v.k j‖=1 := by
  simp only [k,X5,X3,X2,norm_mul,Complex.norm_I,v.x,v.w,mul_one]

lemma three {x y z X Y Z : ℂ} {a b c : ℝ} (e : ‖x-X‖ ≤ a) (f : ‖y-Y‖ ≤ b)
    (g : ‖z-Z‖ ≤ c) (ny : ‖y‖=1) (nz : ‖z‖=1) (nx : ‖X‖=1) (nY : ‖Y‖=1) :
    |(x*y*z).im-(X*Y*Z).im| ≤ a+b+c :=
  (idiff _ _).trans (tprod (tprod e f ny nx) g nz (by rw [norm_mul,nx,nY,one_mul]))
end Arc
end Gap
end
end

/-! ## 13. Relative phases and separation from zero -/
section
open Matrix ComplexConjugate
noncomputable section
namespace Gap
set_option maxHeartbeats 1600000
set_option linter.unusedVariables false
variable {ι : Type} [Fintype ι] [DecidableEq ι]

namespace Arc
variable (v : Arc) {u : ℝ}

lemma unchange (z : ℂ) : ‖z-z‖ ≤ 0 := by simp
lemma align (h : v.Tests u) (u0 : 0<u) (us : u≤1/100000000) (j:N) :
    |v.d j-(v.t j).im| ≤ 2/1000 ∧ |v.D j-(v.t j).im| ≤ 2/1000 ∧
    |v.e j-(v.t j).im| ≤ 2/1000 ∧ |v.f j-(v.k j).im| ≤ 3/1000 ∧
    |v.F j-(v.k j).im| ≤ 3/1000 ∧ |(v.t j * v.k j).re| ≤ 7/1000 := by
  have yn : ∀ i, ‖-Complex.I*v.X2 i‖=1 := by
    intro i; rw [X2,norm_mul,norm_neg,Complex.norm_I,norm_mul,v.x,v.x,mul_one,one_mul]
  have zn : ∀ i, ‖-v.X3 i‖=1 := by
    intro i; rw [norm_neg,X3,X2,norm_mul,norm_mul,v.x,v.x,v.x,mul_one,mul_one]
  have wx : ∀ i, ‖conj (v.W i)‖=1 := fun i => (cn _).trans (v.w _)
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · have r := three (unchange (v.X j)) (v.nz h u0 us (j+1)) (unchange (conj (v.W j)))
      (v.z (j+1)) (wx j) (v.x j) (zn (j+1))
    have eq : (v.X j)*(-v.X3 (j+1))*(conj (v.W j)) = v.t j := by
      simp only [t,k,X5,X4,X3,X2,add_assoc,
        show (1+1:N)=2 by decide,show (1+2:N)=3 by decide,show (2+1:N)=3 by decide,
        show (3+1:N)=4 by decide,show (3+2:N)=5 by decide,show (4+1:N)=5 by decide,
        show (4+2:N)=6 by decide,show (6+1:N)=7 by decide,show (6+2:N)=8 by decide,
        show (7+1:N)=8 by decide]
      ring
    rw [eq] at r
    unfold d; exact r.trans (by norm_num)
  · have r := three (v.nz h u0 us j) (unchange (v.X (j+3))) (unchange (conj (v.W j)))
      (v.x (j+3)) (wx j) (zn j) (v.x (j+3))
    have eq : (-v.X3 j)*(v.X (j+3))*(conj (v.W j)) = v.t j := by
      simp only [t,k,X5,X4,X3,X2,add_assoc,
        show (1+1:N)=2 by decide,show (1+2:N)=3 by decide,show (2+1:N)=3 by decide,
        show (3+1:N)=4 by decide,show (3+2:N)=5 by decide,show (4+1:N)=5 by decide,
        show (4+2:N)=6 by decide,show (6+1:N)=7 by decide,show (6+2:N)=8 by decide,
        show (7+1:N)=8 by decide]
      ring
    rw [eq] at r
    unfold D; exact r.trans (by norm_num)
  · have r := three (v.ny h u0 us j) (v.ny h u0 us (j+2)) (unchange (conj (v.W j)))
      (v.y (j+2)) (wx j) (yn j) (yn (j+2))
    have eq : (-Complex.I*v.X2 j)*(-Complex.I*v.X2 (j+2))*(conj (v.W j)) = v.t j := by
      simp only [t,k,X5,X4,X3,X2,add_assoc,
        show (1+1:N)=2 by decide,show (1+2:N)=3 by decide,show (2+1:N)=3 by decide,
        show (3+1:N)=4 by decide,show (3+2:N)=5 by decide,show (4+1:N)=5 by decide,
        show (4+2:N)=6 by decide,show (6+1:N)=7 by decide,show (6+2:N)=8 by decide,
        show (7+1:N)=8 by decide]
      linear_combination (v.X j*v.X (j+1)*v.X (j+2)*v.X (j+3)*conj (v.W j))*Complex.I_mul_I
    rw [eq] at r
    unfold e; exact r.trans (by norm_num)
  · have r := three (unchange (v.W j)) (v.ny h u0 us (j+4)) (v.nz h u0 us (j+6))
      (v.y (j+4)) (v.z (j+6)) (v.w j) (yn (j+4))
    have eq : (v.W j)*(-Complex.I*v.X2 (j+4))*(-v.X3 (j+6)) = v.k j := by
      simp only [t,k,X5,X4,X3,X2,add_assoc,
        show (1+1:N)=2 by decide,show (1+2:N)=3 by decide,show (2+1:N)=3 by decide,
        show (3+1:N)=4 by decide,show (3+2:N)=5 by decide,show (4+1:N)=5 by decide,
        show (4+2:N)=6 by decide,show (6+1:N)=7 by decide,show (6+2:N)=8 by decide,
        show (7+1:N)=8 by decide]
      ring
    rw [eq] at r
    unfold f; exact r.trans (by norm_num)
  · have r := three (unchange (v.W j)) (v.nz h u0 us (j+4)) (v.ny h u0 us (j+7))
      (v.z (j+4)) (v.y (j+7)) (v.w j) (zn (j+4))
    have eq : (v.W j)*(-v.X3 (j+4))*(-Complex.I*v.X2 (j+7)) = v.k j := by
      simp only [t,k,X5,X4,X3,X2,add_assoc,
        show (1+1:N)=2 by decide,show (1+2:N)=3 by decide,show (2+1:N)=3 by decide,
        show (3+1:N)=4 by decide,show (3+2:N)=5 by decide,show (4+1:N)=5 by decide,
        show (4+2:N)=6 by decide,show (6+1:N)=7 by decide,show (6+2:N)=8 by decide,
        show (7+1:N)=8 by decide]
      ring
    rw [eq] at r
    unfold F; exact r.trans (by norm_num)
  · have r := three (v.nz h u0 us j) (v.nz h u0 us (j+3)) (v.nz h u0 us (j+6))
      (v.z (j+3)) (v.z (j+6)) (zn j) (zn (j+3))
    have eq : (-v.X3 j)*(-v.X3 (j+3))*(-v.X3 (j+6)) = - (v.X4 j*v.X5 j) := by
      simp only [t,k,X5,X4,X3,X2,add_assoc,
        show (1+1:N)=2 by decide,show (1+2:N)=3 by decide,show (2+1:N)=3 by decide,
        show (3+1:N)=4 by decide,show (3+2:N)=5 by decide,show (4+1:N)=5 by decide,
        show (4+2:N)=6 by decide,show (6+1:N)=7 by decide,show (6+2:N)=8 by decide,
        show (7+1:N)=8 by decide]
      ring
    rw [eq] at r
    have ee : v.t j * v.k j = -Complex.I * (v.X4 j*v.X5 j) := by
      unfold t k
      calc
        _ = -Complex.I * (v.X4 j*v.X5 j)*(v.W j*conj (v.W j)) := by ring
        _ = _ := by rw [unim (v.w j),mul_one]
    rw [ee,Complex.mul_re]
    have a := v.q3small h u0 us j
    unfold c at a
    simp only [Complex.neg_re, Complex.neg_im, Complex.I_re,Complex.I_im,zero_mul] at r ⊢
    apply abs_le.mpr; constructor <;> linarith only [abs_le.mp r,abs_le.mp a,us]

lemma scalar {s r t p : ℝ} (s1 : r^2+s^2=1) (t1 : p^2+t^2=1)
    (a : |r*p-s*t| ≤ 7/1000) (b : |3*s-2*t| ≤ 14/1000) :
    52/100 ≤ |s| ∧ |s| ≤ 58/100 := by
  have l : |r*p+s*t| ≤ 2 := by
    apply abs_le.mpr
    constructor <;> nlinarith only [s1,t1,sq_nonneg (r-p),sq_nonneg (r+p),
      sq_nonneg (s-t),sq_nonneg (s+t)]
  have m : |3*s+2*t| ≤ 5 := by
    have u : |s| ≤ 1 := by nlinarith [sq_abs s,sq_nonneg r]
    have v : |t| ≤ 1 := by nlinarith [sq_abs t,sq_nonneg p]
    exact abs_le.mpr (by constructor <;> linarith [abs_le.mp u,abs_le.mp v])
  have h := mul_le_mul a l (abs_nonneg _) (by norm_num)
  have g := mul_le_mul b m (abs_nonneg _) (by norm_num)
  rw [← abs_mul, show (r*p-s*t)*(r*p+s*t)=1-s^2-t^2 by
    linear_combination p^2*s1+(1-s^2)*t1] at h
  rw [← abs_mul] at g
  constructor <;> nlinarith only [abs_le.mp h,abs_le.mp g,sq_abs s,abs_nonneg s]

lemma spaced (h : v.Tests u) (u0 : 0<u) (us : u≤1/100000000) (j:N) :
    52/100 ≤ |(v.t j).im| ∧ |(v.t j).im| ≤ 58/100 := by
  obtain ⟨a,b,c',d',e',f'⟩ := v.align h u0 us j
  apply scalar (r:=(v.t j).re) (p:=(v.k j).re) (t:=(v.k j).im)
    (by rw [parts,nt]; norm_num) (by rw [parts,nk]; norm_num) f'
  have k := h.q4 j
  unfold Q4 at k
  rw [show -u*(v.d j+v.D j+v.e j)+u*(v.f j+v.F j)+u^2*(v.g (j+8)+v.g (j+4)) =
    u*(-(v.d j+v.D j+v.e j)+(v.f j+v.F j)+u*(v.g (j+8)+v.g (j+4))) by ring,
    abs_mul,abs_of_pos u0,div_eq_mul_one_div] at k
  have l := abs_le.mp (le_of_mul_le_mul_left k u0)
  have g : |v.g (j+8)+v.g (j+4)| ≤ 2 := by
    exact abs_le.mpr (by constructor <;> linarith only [abs_le.mp (v.boundg (j+8)),abs_le.mp (v.boundg (j+4))])
  have y := mul_le_mul_of_nonneg_left g u0.le
  rw [← abs_of_pos u0,← abs_mul,abs_of_pos u0] at y
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp y,l,us,abs_le.mp a,abs_le.mp b,abs_le.mp c',abs_le.mp d',abs_le.mp e']
end Arc
end Gap
end
end

/-! ## 14. An obstruction from nine signs and two means -/
section
open Matrix ComplexConjugate
noncomputable section
namespace Gap
set_option maxHeartbeats 1600000
set_option linter.unusedVariables false
variable {ι : Type} [Fintype ι] [DecidableEq ι]

namespace Arc
lemma shift9 (f : N → ℝ) (a : N) : (∑ j, f (j+a)) = ∑ j, f j :=
  Equiv.sum_comp (Equiv.addRight a) f

lemma sumbd {f : N → ℝ} {t : ℝ} (g : ∀ i, f i ≤ t) :
    ∑ i, f i ≤ 9*t := by
  simpa [N] using Finset.sum_le_card_nsmul Finset.univ f t (fun i _ => g i)

lemma slower {f : N → ℝ} {t : ℝ} (g : ∀ i, t ≤ f i) :
    9*t ≤ ∑ i, f i := by
  have w := sumbd (f:=fun i => -f i) (t:=-t) fun i => neg_le_neg (g i)
  rw [Finset.sum_neg_distrib] at w; linarith

lemma odd9 (f : N → ℝ) (m : ∀ j, 52/100 ≤ |f j| ∧ |f j| ≤ 58/100)
    (low : -(4/100) ≤ ∑ j, f j) (high : ∑ j, f j ≤ 4/100) : False := by
  let k := fun j => if 0 ≤ f j then (1:ℤ) else 0
  have h : ∀ i, |f i-(2*(k i:ℝ)-1)*(55/100)| ≤ 3/100 := by
    intro i
    have t := m i
    dsimp only [k]; split
    · rename_i g; rw [abs_of_nonneg g] at t
      rw [Int.cast_one]; apply abs_le.mpr; constructor <;> linarith
    · rename_i g; rw [abs_of_neg (lt_of_not_ge g)] at t
      rw [Int.cast_zero]; apply abs_le.mpr; constructor <;> linarith
  have r := rsum h
  rw [Finset.sum_sub_distrib,← Finset.sum_mul,Finset.sum_sub_distrib,← Finset.mul_sum,
    ← Int.cast_sum] at r
  simp only [count,N,Finset.sum_const,Finset.card_univ,Fintype.card_fin, Nat.cast_ofNat,
    nsmul_eq_mul,mul_one] at r
  by_cases g : (∑ j, k j) ≤ 4
  · have e : ((∑ j, k j : ℤ) : ℝ) ≤ 4 := by exact_mod_cast g
    linarith only [low,abs_le.mp r,e]
  · have e : (5:ℝ) ≤ ((∑ j, k j : ℤ) : ℝ) := by
      exact_mod_cast (show 5 ≤ ∑ j,k j by omega)
    linarith only [high,abs_le.mp r,e]

variable (v : Arc) {u : ℝ}

lemma mean1 (u : ℝ) : (∑ j, v.Q1 u j) =
    2*(∑ j,v.a j)+(∑ j,v.b j)+(∑ j,v.B j)+u*((∑ j,v.d j)+(∑ j,v.D j))+u^2*(∑ j,v.g j) := by
  simp only [Q1,Finset.sum_add_distrib, ← Finset.mul_sum, shift9]
  ring
lemma mean2 (u : ℝ) : (∑ j, (v.Q1 u j-v.Q2 u j+v.Q4 u j)) =
    3*(∑ j,v.a j)-3*u*(∑ j,v.e j)+3*u^2*(∑ j,v.g j) := by
  simp only [Q1,Q2,Q4,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    Finset.sum_neg_distrib,← Finset.mul_sum,shift9]
  ring

theorem impossible (h : v.Tests u) (u0 : 0<u) (us : u≤1/100000000) : False := by
  have a := sumbd (fun j => (abs_le.mp (v.bounda j)).2)
  have g := sumbd (fun j => (abs_le.mp (v.boundg j)).2)
  have g' := mul_le_mul_of_nonneg_left g (sq_nonneg u)
  have sm := mul_le_mul_of_nonneg_left us u0.le
  apply odd9 (fun j => (v.t j).im) (v.spaced h u0 us)
  · have b := sumbd (fun j => (abs_le.mp (v.boundb j)).2)
    have B := sumbd (fun j => (abs_le.mp (v.boundB j)).2)
    have l := slower (f:=v.Q1 u) (t:=4-u/1000)
      (fun i => by linarith only [abs_le.mp (h.q1 i)])
    rw [v.mean1] at l
    have k := sumbd (f:=fun i => v.d i+v.D i-2*(v.t i).im) (t:=4/1000) (fun i => by
      obtain ⟨d,D,_⟩ := v.align h u0 us i
      linarith only [abs_le.mp d,abs_le.mp D])
    rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum] at k
    apply le_of_mul_le_mul_left _ u0
    linarith only [mul_le_mul_of_nonneg_left k u0.le,sm,u0,g',b,B,a,l]
  · have l := slower (f:=fun i => v.Q1 u i - v.Q2 u i + v.Q4 u i) (t:=3-3*u/1000)
      (fun i => by linarith only [abs_le.mp (h.q1 i),abs_le.mp (h.q2 i),abs_le.mp (h.q4 i)])
    rw [v.mean2] at l
    have k := sumbd (f:=fun i => (v.t i).im-v.e i) (t:=2/1000) (fun i => by
      linarith only [abs_le.mp (v.align h u0 us i).2.2.1])
    rw [Finset.sum_sub_distrib] at k
    apply le_of_mul_le_mul_left _ u0
    linarith only [mul_le_mul_of_nonneg_left k u0.le,sm,u0,g',a,l]
end Arc
end Gap
end
end

/-! ## 15. The nine-index template -/
section
open Matrix ComplexConjugate
noncomputable section
namespace Gap
set_option maxHeartbeats 1600000
set_option linter.unusedVariables false
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def entries (i : N) : ℂ := match i.val with
  | 1 | 8 => 1
  | 2 => -Complex.I
  | 3 | 6 => -1
  | 7 => Complex.I
  | _ => 0
def H9 : Mat N := Matrix.of (fun i j => entries (j-i))
lemma h9s (j r : N) : H9 j (j+r)=entries r := by
  simp only [H9,of_apply,add_sub_cancel_left]
lemma h9 : Template H9 := by
  have a : ∀ d : N, conj (entries d)=entries (-d) := by
    intro d; fin_cases d
    · change conj (0 : ℂ) = 0; simp
    · change conj (1 : ℂ) = 1; simp
    · change conj (-Complex.I : ℂ) = Complex.I; simp
    · change conj (-1 : ℂ) = -1; simp
    · change conj (0 : ℂ) = 0; simp
    · change conj (0 : ℂ) = 0; simp
    · change conj (-1 : ℂ) = -1; simp
    · change conj (Complex.I : ℂ) = -Complex.I; simp
    · change conj (1 : ℂ) = 1; simp
  constructor
  · ext i j
    simp only [H9,of_apply,conjTranspose_apply,Complex.star_def,a,neg_sub]
  · intro i j
    have b : ∀ k, ‖entries k‖ = 0 ∨ ‖entries k‖ = 1 := by
      intro k; fin_cases k
      · change ‖(0:ℂ)‖ = 0 ∨ ‖(0:ℂ)‖=1; simp
      · change ‖(1:ℂ)‖ = 0 ∨ ‖(1:ℂ)‖=1; simp
      · change ‖(-Complex.I:ℂ)‖ = 0 ∨ ‖(-Complex.I:ℂ)‖=1; simp
      · change ‖(-1:ℂ)‖ = 0 ∨ ‖(-1:ℂ)‖=1; simp
      · change ‖(0:ℂ)‖ = 0 ∨ ‖(0:ℂ)‖=1; simp
      · change ‖(0:ℂ)‖ = 0 ∨ ‖(0:ℂ)‖=1; simp
      · change ‖(-1:ℂ)‖ = 0 ∨ ‖(-1:ℂ)‖=1; simp
      · change ‖(Complex.I:ℂ)‖ = 0 ∨ ‖(Complex.I:ℂ)‖=1; simp
      · change ‖(1:ℂ)‖ = 0 ∨ ‖(1:ℂ)‖=1; simp
    exact b _
def start : Arc := ⟨fun _ => 1,fun _ => -Complex.I,fun _ => -1,fun _ => 1,
  by simp,by simp,by simp,by simp⟩

lemma fits_start : start.Fits H9 0 := by
  constructor
  · intro i j
    exact congrArg (fun M : Mat N => M j i) h9.herm.symm
  · intro i; simp only [H9,of_apply, sub_self]; rfl
  · intro j; rw [h9s]; rfl
  · intro j; rw [h9s]; rfl
  · intro j; rw [h9s]; rfl
  · intro j; rw [h9s]; rw [Complex.ofReal_zero,zero_mul]; rfl

lemma no9 {G : Mat N} {u : ℝ} (m : Model G H9 u (u/1000)) (p : 0<u) (s : u≤1/100000000) : False := by
  have ne (j r : N) (hr : r≠0) : j≠j+r :=
    fun x => hr (add_left_cancel (x.symm.trans (add_zero _).symm))
  have n1 (j:N) : ‖G j (j+1)‖=1 := by
    rw [m.len _ _ (ne j 1 (by decide)),h9s,show entries 1 = 1 by rfl]
    simp
  have n2 (j:N) : ‖G j (j+2)‖=1 := by
    rw [m.len _ _ (ne j 2 (by decide)),h9s,show entries 2 = -Complex.I by rfl]
    simp
  have n3 (j:N) : ‖G j (j+3)‖=1 := by
    rw [m.len _ _ (ne j 3 (by decide)),h9s,show entries 3 = -1 by rfl]
    simp
  have n4 (j:N) : ‖G j (j+4)‖=u := by
    rw [m.len _ _ (ne j 4 (by decide)),h9s,show entries 4 = 0 by rfl]
    simp
  let v : Arc := ⟨fun j => G j (j+1),fun j => G j (j+2),fun j => G j (j+3),
    fun j => phase (G j (j+4)),n1,n2,n3,fun _ => phase_unit _⟩
  have vg : v.Fits G u := by
    refine ⟨m.herm,m.diag,fun _ => rfl,fun _ => rfl,fun _ => rfl,?_⟩
    intro j
    have eq := phase_mul (G j (j+4))
    rw [n4 j] at eq
    exact eq.symm
  apply v.impossible _ p s
  constructor
  · intro j
    have t := m.err j (j+1) (ne _ _ (by decide))
    have a : start.Q1 0 j = 4 := by
      norm_num [Arc.Q1,Arc.a,Arc.b,Arc.B,Arc.c,Arc.d,Arc.D,Arc.e,Arc.f,Arc.F,Arc.g,start]
    rw [v.alg1 vg,start.alg1 fits_start,a] at t
    exact t
  · intro j
    have t := m.err j (j+2) (ne _ _ (by decide))
    have a : start.Q2 0 j = 1 := by
      norm_num [Arc.Q2,Arc.a,Arc.b,Arc.B,Arc.c,Arc.d,Arc.D,Arc.e,Arc.f,Arc.F,Arc.g,start]
    rw [v.alg2 vg,start.alg2 fits_start,a] at t
    exact t
  · intro j
    have t := m.err j (j+3) (ne _ _ (by decide))
    have a : start.Q3 0 j = -2 := by
      norm_num [Arc.Q3,Arc.a,Arc.b,Arc.B,Arc.c,Arc.d,Arc.D,Arc.e,Arc.f,Arc.F,Arc.g,start]
    rw [v.alg3 vg,start.alg3 fits_start,a] at t
    exact t
  · intro j
    have t := m.err j (j+4) (ne _ _ (by decide))
    have a : start.Q4 0 j = 0 := by
      norm_num [Arc.Q4,Arc.a,Arc.b,Arc.B,Arc.c,Arc.d,Arc.D,Arc.e,Arc.f,Arc.F,Arc.g,start]
    rw [v.alg4 vg,start.alg4 fits_start,a,sub_zero] at t
    exact t
end Gap
end
end

/-! ## 16. Cyclic subgroups and translation invariance -/
section
open Matrix ComplexConjugate
noncomputable section
namespace Gap
set_option maxHeartbeats 1600000
set_option linter.unusedVariables false
variable {ι : Type} [Fintype ι] [DecidableEq ι]

open scoped Classical
variable [AddCommGroup ι]

def Circulant (U : Mat ι) := ∀ k i j, U (k+i) (k+j) = U i j

lemma smooth_sym (l : ℝ) : Circulant (smooth ι l) := by
  intro k i j; simp [smooth]

lemma cayley_sym {u h : ℝ} {H U : Mat ι} (sc : Scale ι u h) (hh : Template H)
    (cs : Circulant H) (eq : left h H * U = (left h H)ᴴ) : Circulant U := by
  obtain ⟨R,hr⟩ : ∃ R : Mat ι, left h H*R=1 := by
    apply near_inv _ _ sc.h0 sc.nh
    intro i j
    rw [Matrix.smul_apply,smul_eq_mul,norm_mul,nc sc.h0]
    exact mul_le_of_le_one_right (by linarith [sc.h0]) (hh.b i j)
  intro k
  let p := Equiv.addLeft k
  have a : (left h H).submatrix p p = left h H := by
    ext i j
    change left h H (k+i) (k+j)=left h H i j
    simp [left,one_apply,cs k i j]
  have b := congrArg (fun M : Mat ι => M.submatrix p p) eq
  dsimp only at b
  rw [← submatrix_mul_equiv _ _ _ p, ←conjTranspose_submatrix,a,←eq] at b
  have q := congrArg (fun X : Mat ι => R * X) b
  dsimp only at q
  rw [←Matrix.mul_assoc,both hr,one_mul,←Matrix.mul_assoc,both hr,one_mul] at q
  exact fun i j => congrArg (fun X : Mat ι => X i j) q

def subgroup (f : N ↪ ι) : ι → ℂ := fun r =>
  if h : r ∈ Set.range f then entries (Classical.choose h) else 0
def cyclicH (f : N ↪ ι) : Mat ι := Matrix.of fun i j => subgroup f (j-i)
lemma subAt (f : N ↪ ι) (d : N) : subgroup f (f d) = entries d := by
  have hi : f d ∈ Set.range f := ⟨d,rfl⟩
  simp only [subgroup,dif_pos hi,f.injective (Classical.choose_spec hi)]
lemma subOff (f : N ↪ ι) (r : ι) (hr : r ∉ Set.range f) : subgroup f r = 0 := dif_neg hr
lemma subBlock (f : N ↪ ι) (hf : ∀ i j, f (i-j) = f i-f j) :
    block (cyclicH f) f=H9 := by
  ext i j
  simp only [block,cyclicH,of_apply,←hf,subAt,H9]
lemma subOut (f : N ↪ ι) (hf : ∀ i j, f (i-j) = f i-f j) :
    ∀ i k, k ∉ Set.range f → cyclicH f (f i) k = 0 := by
  intro i k hk
  apply subOff
  rintro ⟨d,h⟩
  apply hk
  refine ⟨i - (0 - d), ?_⟩
  have z : f 0 = 0 := by simpa using hf 0 0
  rw [hf,hf,z,h]
  abel
lemma subT (f : N ↪ ι) (hf : ∀ i j, f (i-j) = f i-f j) : Template (cyclicH f) := by
  have x (i j : ι) (g : j-i ∉ Set.range f) : i-j ∉ Set.range f := by
    rintro ⟨d,h⟩
    have z : f 0 = 0 := by simpa using hf 0 0
    apply g
    exact ⟨0-d,by rw [hf,z,h]; abel⟩
  constructor
  · ext i j
    change conj (subgroup f (i-j)) = subgroup f (j-i)
    by_cases g : j-i ∈ Set.range f
    · obtain ⟨d,hd⟩ := g
      have z : f 0 = 0 := by simpa using hf 0 0
      have k : i-j=f (0-d) := by rw [hf,z,hd]; abel
      rw [k,subAt,← hd,subAt]
      have t : conj (H9 d 0) = H9 0 d := congrArg (fun M : Mat N => M 0 d) h9.herm
      simpa only [H9,of_apply,sub_zero] using t
    · rw [subOff f _ g,subOff f _ (x _ _ g),map_zero]
  · intro i j
    change ‖subgroup f (j-i)‖=0 ∨ ‖subgroup f (j-i)‖=1
    by_cases g : j-i ∈ Set.range f
    · obtain ⟨d,hd⟩ := g
      rw [←hd,subAt]
      simpa only [H9,of_apply,sub_zero] using h9.mag 0 d
    · rw [subOff f _ g]; simp

def nineEmb (m : ℕ) [NeZero m] : N ↪ Fin (9*m) where
  toFun i := ⟨i.val*m,Nat.mul_lt_mul_of_pos_right i.isLt (Nat.pos_of_ne_zero (NeZero.ne m))⟩
  inj' := by
    intro i j t
    apply Fin.ext
    exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero (NeZero.ne m)) (congrArg Fin.val t)
lemma nineSub (m : ℕ) [NeZero m] : ∀ i j, nineEmb m (i-j)=nineEmb m i-nineEmb m j := by
  have add (i j:N) : nineEmb m (i+j)=nineEmb m i+nineEmb m j := by
    apply Fin.ext
    change ((i+j).val)*m = _
    rw [Fin.val_add,Fin.val_add]
    change _ = (i.val*m + j.val*m)%(9*m)
    rw [← Nat.add_mul,Nat.mul_mod_mul_right]
  intro i j
  rw [eq_sub_iff_add_eq,←add,sub_add_cancel]
end Gap
end
end

/-! ## 17. Cyclic counterexamples and exact parameters -/
section
open Matrix ComplexConjugate
noncomputable section
namespace Gap
set_option maxHeartbeats 1600000
set_option linter.unusedVariables false
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Two circulant unitary sources whose probability product lies on the
open radius and admits no unitary lift, with no symmetry assumed of the lift. -/
def Witness (ι : Type) [Fintype ι] [DecidableEq ι] [AddCommGroup ι] (l : ℝ) : Prop :=
  0<l ∧ l<1 ∧ ∃ U W : Mat ι, U*Uᴴ=1 ∧ Uᴴ*U=1 ∧ W*Wᴴ=1 ∧ Wᴴ*W=1 ∧
    Circulant U ∧ Circulant W ∧
    (∀ i j, sq W i j = (if i=j then 1-l else 0)+l/count ι) ∧
    (∀ i j, (∑ k, sq U i k * sq W k j) = (1-l)*sq U i j+l/count ι) ∧
    (¬∃ V, iso V ∧ mixes U V l) ∧
    ¬∃ V : Mat ι, V*Vᴴ=1 ∧ ∀ i j, sq V i j = ∑ k, sq U i k * sq W k j

theorem nineFamily (m : ℕ) [NeZero m] {u h : ℝ} (p : Scale (Fin (9*m)) u h)
    (su : u ≤ 1/100000000) (sm : count (Fin (9*m))^2*u ≤ 1/200000) :
    Witness (Fin (9*m)) (weight (Fin (9*m)) u h) := by
  let f := nineEmb m
  have hf := nineSub m
  have cy : Circulant (cyclicH f) := by intro k i j; simp [cyclicH]
  have cost : 200*count (Fin (9*m))^2*u^2 ≤ u/1000 := by
    linarith [mul_le_mul_of_nonneg_right sm p.u0.le]
  obtain ⟨U,a,eq,ban⟩ := excluded p (subT f hf) f (subOut f hf) (subBlock f hf) cost
    (fun _ e => no9 e p.u0 su)
  have t : count (Fin (9*m)) * weight (Fin (9*m)) u h ≤ 4 :=
    (mul_le_mul_of_nonneg_left p.w2 p.n0.le).trans (p.nu.trans (by linarith [p.us]))
  have w := smooth_ok p.n0 p.w.1 t
  have pos : 0<weight (Fin (9*m)) u h := by
    have hu:=p.u0
    have hh:=p.h0
    have n:=p.n0
    unfold weight
    positivity
  have prod := product a p.n0 p.w.1 t
  refine ⟨pos,by linarith [p.w.2,p.nh],U,smooth _ _,a,both a,w.1,both w.1,
    cayley_sym p (subT f hf) cy eq, smooth_sym _,w.2,prod,ban,?_⟩
  rintro ⟨V,v,r⟩
  exact ban ⟨V,v,fun i j => (r i j).trans (prod i j)⟩

theorem circular_multiples (m : ℕ) [NeZero m] : ∃ l, Witness (Fin (9*m)) l := by
  have n : 1 ≤ count (Fin (9*m)) := by
    simp only [count,Fintype.card_fin]
    have h := Nat.pos_of_ne_zero (NeZero.ne m)
    exact_mod_cast (show 1≤9*m by omega)
  obtain ⟨u,h,p,su,sm⟩ := scale_exists n
  exact ⟨_,nineFamily m p su sm⟩

theorem example9 : Witness (Fin 9) (9 / (10:ℝ)^60) := by
  have p : Scale (Fin (9*1)) (1/10^10) (1/10^20) := by constructor <;> norm_num [count]
  have a := nineFamily 1 p (by norm_num) (by norm_num [count])
  norm_num [weight,count] at a ⊢
  exact a

theorem example5 :
    let H := extendH (Fin.castLEEmb (le_refl 5)) H5
    ∃ U : Mat (Fin 5), U*Uᴴ=1 ∧ left (1/10^12) H * U = (left (1/10^12) H)ᴴ ∧
      ¬∃ V, iso V ∧ mixes U V (5/(10:ℝ)^36) := by
  have p : Scale (Fin 5) (1/10^6) (1/10^12) := by constructor <;> norm_num [count]
  have a := high_family le_rfl p
  norm_num [weight,count] at a ⊢
  exact a

end Gap
end
end

/-! ## 18. Rigidity of star centres at permutations -/
section
open Matrix ComplexConjugate
noncomputable section
namespace Gap
set_option maxHeartbeats 1600000
set_option linter.unusedVariables false
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A centre among all probability tables, with every unitary endpoint allowed. -/
def StarCenter (C : Matrix ι ι ℝ) : Prop :=
  ∀ U : Mat ι, iso U → ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
    ∃ V, iso V ∧ ∀ i j, sq V i j = (1-t)*sq U i j + t*C i j

lemma rowIso (p : Equiv.Perm ι) {U : Mat ι} (h : iso U) :
    iso (U.submatrix p id) := by
  unfold iso
  rw [Matrix.conjTranspose_submatrix]
  change U.submatrix p (Equiv.refl ι) * Uᴴ.submatrix (Equiv.refl ι) p = _
  rw [submatrix_mul_equiv,h]
  ext i j
  simp [one_apply]

lemma near_vertex {C : Matrix ι ι ℝ} (b : ∀ i j, 0 ≤ C i j ∧ C i j ≤ 1)
    {r : ℝ} (rp : 0 < r) (rs : r ≤ 1) {V : Mat ι} (v : iso V)
    (m : ∀ i j, sq V i j = (1-r^2)*sq 1 i j + r^2*C i j)
    {i j : ι} (ne : i ≠ j) :
    C i j - C j i ≤ 16*count ι*r := by
  obtain ⟨A,a,h,d⟩ := dephase v
  obtain ⟨L,rfl⟩ := decomp (V:=A) rp
  have data (k l : ι) : sq (tr r L) k l = (1-r^2)*sq 1 k l + r^2*C k l :=
    (congrArg (fun x : ℝ => x^2) (h k l)).trans (m k l)
  have off (k l : ι) (g : k ≠ l) : sq L k l = C k l := by
    have t := data k l
    rw [tr_sq g] at t
    have q : sq (1 : Mat ι) k l = 0 := by simp [sq,one_apply,g]
    rw [q,mul_zero,zero_add] at t
    exact mul_left_cancel₀ (pow_ne_zero _ rp.ne') t
  have small (k l : ι) : ‖L k l‖ ≤ 2 := by
    by_cases g : k = l
    · subst l
      let x := ‖tr r L k k‖
      have q : x^2 = 1-r^2+r^2*C k k := by
        have s := data k k
        rw [show sq (1 : Mat ι) k k = 1 by simp [sq],mul_one] at s
        exact s
      have nn : 0 ≤ x := norm_nonneg _
      have t : x ≤ 1 := by nlinarith [mul_le_of_le_one_right (sq_nonneg r) (b k k).2]
      have e : (r:ℂ)*Complex.I * L k k = (x:ℂ)-1 := by
        dsimp only [x]; rw [← d k,tr_apply,if_pos rfl]; ring
      have w := congrArg norm e
      rw [norm_mul,nsm,abs_of_pos rp,Complex.norm_I,mul_one,← Complex.ofReal_one,
        ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (by linarith)] at w
      apply le_of_mul_le_mul_left _ rp
      nlinarith [mul_nonneg (sq_nonneg r) (b k k).1,mul_nonneg nn (sub_nonneg.mpr t)]
    · have w := (off k l g).le.trans (b k l).2
      unfold sq at w
      nlinarith
  rw [←off i j ne,←off j i ne.symm,ident rp a]
  have vq : |q L i j| ≤ count ι*8 := rsum (fun _ => tb (small _ _) (small _ _) (small _ _))
  linarith [mul_le_mul_of_nonneg_left (abs_le.mp vq).2 rp.le,
    mul_nonneg (sq_nonneg r) (sq_nonneg ‖(L*Lᴴ) i j‖)]

lemma limitsym {C : Matrix ι ι ℝ} (c : StarCenter C) (b : ∀ i j, 0 ≤ C i j ∧ C i j ≤ 1)
    (p : Equiv.Perm ι) {i j : ι} (ne : i ≠ j) : C (p i) j ≤ C (p j) i := by
  by_contra! bad
  let s := C (p i) j - C (p j) i
  have pos : 0<s := sub_pos.mpr bad
  have n : 0 ≤ count ι := by unfold count; positivity
  let r := s / (16*count ι+1)
  have rp : 0<r := by dsimp only [r]; positivity
  have rs : r * (16*count ι+1) = s := div_mul_cancel₀ _ (by positivity)
  have h : s ≤ 1 := by dsimp only [s]; linarith [(b (p i) j).2,(b (p j) i).1]
  have rt : r ≤ 1 := by nlinarith [mul_nonneg rp.le n]
  obtain ⟨V,v,m⟩ := c _ (rowIso p.symm (U:=1) (by simp [iso])) (r^2) (sq_nonneg _) (by nlinarith)
  have a := near_vertex (C:=fun k l => C (p k) l) (fun k l => b (p k) l)
    rp rt (rowIso p v) (fun k l => by simpa [sq] using m (p k) l) ne
  change s ≤ 16*count ι*r at a
  linarith

lemma twoImages (i j a b : ι) (ne : i ≠ j) (ab : a ≠ b) :
    ∃ p : Equiv.Perm ι, p i = a ∧ p j = b := by
  let t := Equiv.swap i a
  have hi : t i = a := Equiv.swap_apply_left _ _
  have hj : a ≠ t j := hi ▸ t.injective.ne ne
  refine ⟨t.trans (Equiv.swap (t j) b),?_,?_⟩
  · simp only [Equiv.trans_apply,hi,Equiv.swap_apply_of_ne_of_ne hj ab]
  · exact Equiv.swap_apply_left _ _

theorem unique_center {C : Matrix ι ι ℝ} (n : 3 ≤ Fintype.card ι) (c : StarCenter C) :
    ∀ i j, C i j = 1/count ι := by
  obtain ⟨U,v,u⟩ := c 1 (by simp [iso]) 1 zero_le_one le_rfl
  simp only [sub_self,zero_mul,zero_add,one_mul] at u
  have b (i j : ι) : 0 ≤ C i j ∧ C i j ≤ 1 := by
    rw [← u i j]
    refine ⟨sq_nonneg _,?_⟩
    rw [←unitRow U v i]
    exact Finset.single_le_sum (f:=fun k => sq U i k) (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
  have diff (a b' i j : ι) (ab : a ≠ b') (ij : i ≠ j) : C a j = C b' i := by
    obtain ⟨p,h,k⟩ := twoImages i j a b' ij ab
    rw [←h,←k]
    exact le_antisymm (limitsym c b p ij) (limitsym c b p ij.symm)
  have col (a b' j : ι) : C a j = C b' j := by
    have q : ({a,b'} : Finset ι).card < (Finset.univ : Finset ι).card := by
      rw [Finset.card_univ]
      have w := Finset.card_insert_le a ({b'} : Finset ι)
      rw [Finset.card_singleton] at w
      omega
    obtain ⟨d,da⟩ : ∃ d, d ∉ ({a,b'} : Finset ι) := by
      by_contra! hh
      exact (not_le.mpr q) (Finset.card_le_card (fun k _ => hh k))
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at da
    obtain ⟨k,kj⟩ : ∃ k, k ≠ j := by
      by_cases z : d=j
      · exact ⟨a,z ▸ (Ne.symm da.1)⟩
      · exact ⟨d,z⟩
    exact (diff a d k j (Ne.symm da.1) kj).trans (diff b' d k j (Ne.symm da.2) kj).symm
  intro i j
  have w : iso Uᴴ := by unfold iso; rw [conjTranspose_conjTranspose]; exact both v
  have z := unitRow Uᴴ w j
  have m (k : ι) : sq Uᴴ j k = C i j := by
    rw [← col k i j,← u]
    simp [sq,Matrix.conjTranspose_apply,Complex.star_def,cn]
  simp only [m,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at z
  have p : 0 < count ι := by unfold count; exact_mod_cast (show 0 < Fintype.card ι by omega)
  rw [eq_div_iff p.ne',mul_comm]
  exact z

theorem no_center_ge_five (n : ℕ) (h : 5 ≤ n) :
    ¬∃ C : Matrix (Fin n) (Fin n) ℝ, StarCenter C := by
  rintro ⟨C,c⟩
  have z := unique_center (C:=C) (by rw [Fintype.card_fin]; omega) c
  obtain ⟨U,t,a,_,lo,hi,bad⟩ := failure_ge_five n h
  obtain ⟨V,v,m⟩ := c U a t lo.le hi.le
  apply bad
  refine ⟨V,v,fun i j => ?_⟩
  simpa only [z,mul_one_div,sq] using m i j

end Gap
end
end

/-! ## 19. Failure of multiplication in every order at least five -/
section
open Matrix ComplexConjugate
noncomputable section
namespace Gap
set_option maxHeartbeats 1600000
set_option linter.unusedVariables false
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The flat-noise factor is itself unistochastic. The product obstruction
is unrestricted, even though the second factor has only two entry values. -/
theorem product_ge_five (n : ℕ) (hn : 5 ≤ n) :
    ∃ (U W : Mat (Fin n)) (l : ℝ), U*Uᴴ=1 ∧ Uᴴ*U=1 ∧ W*Wᴴ=1 ∧ Wᴴ*W=1 ∧
      0 < l ∧ l < 1 ∧
      (∀ i j, sq W i j = (if i=j then 1-l else 0)+l/count (Fin n)) ∧
      (∀ i j, (∑ k, sq U i k * sq W k j) = (1-l)*sq U i j+l/count (Fin n)) ∧
      ¬∃ V : Mat (Fin n), V*Vᴴ=1 ∧ ∀ i j, sq V i j = ∑ k, sq U i k * sq W k j := by
  have one : 1 ≤ count (Fin n) := by
    simp only [count,Fintype.card_fin]
    exact_mod_cast (by omega : 1 ≤ n)
  obtain ⟨u,h,p,_⟩ := scale_exists one
  obtain ⟨U,a,_,ban⟩ := high_family hn p
  have t : count (Fin n) * weight (Fin n) u h ≤ 4 :=
    (mul_le_mul_of_nonneg_left p.w2 p.n0.le).trans (p.nu.trans (by linarith [p.us]))
  have w := smooth_ok p.n0 p.w.1 t
  have pos : 0<weight (Fin n) u h := by
    have hu:=p.u0
    have hh:=p.h0
    have n0:=p.n0
    unfold weight
    positivity
  have prod := product (U:=U) a p.n0 p.w.1 t
  refine ⟨U,smooth _ _,_,a,both a,w.1,both w.1,pos,by linarith [p.w.2,p.nh],w.2,prod,?_⟩
  rintro ⟨V,v,r⟩
  exact ban ⟨V,v,fun i j => (r i j).trans (prod i j)⟩
end Gap
end
end

/-! ## Definitions, public statements and axiom audit -/

#print Gap.count

#print Gap.iso

#print Gap.sq

#print Gap.weight

#print Gap.left

#print Gap.mixes

#print Gap.Scale

#print Gap.Fails

#print Gap.StarCenter

#print Gap.Circulant

#print Gap.Witness

#check Gap.failure_ge_five
#print axioms Gap.failure_ge_five

#check Gap.high_family
#print axioms Gap.high_family

#check Gap.order_five
#print axioms Gap.order_five

#check Gap.example5
#print axioms Gap.example5

#check Gap.nineFamily
#print axioms Gap.nineFamily

#check Gap.circular_multiples
#print axioms Gap.circular_multiples

#check Gap.example9
#print axioms Gap.example9

#check Gap.unique_center
#print axioms Gap.unique_center

#check Gap.no_center_ge_five
#print axioms Gap.no_center_ge_five

#check Gap.product_ge_five
#print axioms Gap.product_ge_five
