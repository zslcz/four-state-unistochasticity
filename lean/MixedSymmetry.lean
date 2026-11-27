import AuditAlgebra
import Mathlib.Data.Complex.Abs
import Mathlib.Data.Matrix.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

noncomputable section
open ComplexConjugate
namespace FourState
set_option maxHeartbeats 1200000

abbrev Vec := Fin 4 → ℂ
abbrev Table := Fin 4 → Fin 4 → ℝ
def dot (u v : Vec) := u 0*conj (v 0)+u 1*conj (v 1)+u 2*conj (v 2)+u 3*conj (v 3)
/-- U j is column j; the table itself is indexed by row, then column. -/
def Unistochastic (T : Table) : Prop :=
  ∃ U : Fin 4 → Vec, (∀ j k, dot (U j) (U k) = if j=k then 1 else 0) ∧
    ∀ i j, Complex.normSq (U j i) = T i j
def mixedTable (a b c d p k : ℝ) : Table :=
  ![![a,a,b,b],![c,c,d,d],
    ![(b+d+p)/2,(b+d-p)/2,(a+c+k)/2,(a+c-k)/2],
    ![(b+d-p)/2,(b+d+p)/2,(a+c-k)/2,(a+c+k)/2]]

private theorem threeBound (u v w z : ℂ) (h : u+v+w+z=0) :
    Complex.abs u ≤ Complex.abs v+Complex.abs w+Complex.abs z := by
  have he : u = -((v+w)+z) := by linear_combination h
  rw [he, map_neg_eq_map]
  exact (Complex.abs.add_le _ _).trans (add_le_add_right (Complex.abs.add_le _ _) _)

private theorem columnBracelet (u v w z : ℂ) (hs : u+v+w+z=0)
    (hz : Complex.abs w=Complex.abs z) :
    (Complex.abs u-Complex.abs v)^2 ≤ 4*Complex.normSq w := by
  have h₁ := threeBound u v w z hs
  have h₂ := threeBound v u w z (by simpa only [add_comm v u] using hs)
  have p : 0 ≤ 2*Complex.abs w+(Complex.abs u-Complex.abs v) := by linarith
  have q : 0 ≤ 2*Complex.abs w-(Complex.abs u-Complex.abs v) := by linarith
  nlinarith [mul_nonneg p q, Complex.sq_abs w]

private theorem pairNecessary {U V : Vec} {a c e f : ℝ}
    (ho : dot U V=0) (ha : 0≤a) (hc : 0≤c)
    (h : ∀ i : Fin 4, Complex.normSq (U i)*Complex.normSq (V i) =
                  (![a*a,c*c,e*f,f*e] : Fin 4 → ℝ) i) :
    (a-c)^2 ≤ 4*e*f := by
  let z := fun i : Fin 4 => U i*conj (V i)
  have hz (i : Fin 4) : Complex.normSq (z i) = (![a*a,c*c,e*f,f*e] : Fin 4 → ℝ) i := by
    simpa [z, Complex.normSq_mul, Complex.normSq_conj] using h i
  have h0 : Complex.abs (z 0)=a := by rw [Complex.abs_apply,hz]; exact Real.sqrt_mul_self ha
  have h1 : Complex.abs (z 1)=c := by rw [Complex.abs_apply,hz]; exact Real.sqrt_mul_self hc
  have h23 : Complex.abs (z 2)=Complex.abs (z 3) := by
    simp only [Complex.abs_apply,hz]; change Real.sqrt (e*f) = Real.sqrt (f*e); rw [mul_comm e f]
  have bound := columnBracelet (z 0) (z 1) (z 2) (z 3) ho h23
  rw [h0,h1,hz] at bound
  change (a-c)^2 ≤ 4*(e*f) at bound
  linarith

theorem mixedNecessary {a b c d p k : ℝ} (ab : a+b=1/2) (cd : c+d=1/2)
    (realized : Unistochastic (mixedTable a b c d p k)) :
    p^2≤4*b*d ∧ k^2≤4*a*c := by
  obtain ⟨U,unit,prob⟩ := realized
  have pos (i j : Fin 4) : 0 ≤ mixedTable a b c d p k i j := prob i j ▸ Complex.normSq_nonneg _
  have h₁ := @pairNecessary (U 0) (U 1) a c ((b+d+p)/2) ((b+d-p)/2)
    (by simpa using unit 0 1) (pos 0 0) (pos 1 0) (by
       intro i; rw [prob,prob]; fin_cases i <;> rfl)
  have h₂ := @pairNecessary (U 2) (U 3) b d ((a+c+k)/2) ((a+c-k)/2)
    (by simpa using unit 2 3) (pos 0 2) (pos 1 2) (by
       intro i; rw [prob,prob]; fin_cases i <;> rfl)
  have eq : (a-c)^2=(b-d)^2 := by rw [show a=1/2-b by linarith,show c=1/2-d by linarith]; ring
  constructor <;> nlinarith

private theorem phase (r v : ℝ) (bound : v^2≤r^2) :
    ∃ z : ℂ, z*conj z=1 ∧ r*z.re=v := by
  by_cases hr : r=0
  · subst r; exact ⟨1,by simp,by simp; nlinarith [sq_nonneg v]⟩
  let x := v/r
  have hx : x^2≤1 := by
    dsimp [x]; rw [div_pow, div_le_iff (sq_pos_of_ne_zero hr)]; simpa using bound
  let z : ℂ := ⟨x, Real.sqrt (1-x^2)⟩
  have n : Complex.normSq z=1 := by
    rw [Complex.normSq_mk]; nlinarith [Real.sq_sqrt (sub_nonneg.mpr hx)]
  refine ⟨z,by rw [Complex.mul_conj,n]; simp,?_⟩
  change r*(v/r)=v; field_simp

private def rotate (r : ℝ) (u : Vec) : Vec :=
  ![u 0,u 1,(r:ℂ)*(u 2+u 3),(r:ℂ)*(u 2-u 3)]

private theorem rotateDot (r : ℝ) (hr : 2*r^2=1) (u v : Vec) :
    dot (rotate r u) (rotate r v)=dot u v := by
  have hh : 2*(r:ℂ)^2=1 := by exact_mod_cast hr
  change u 0*conj (v 0)+u 1*conj (v 1)+_+_=_
  simp [rotate,dot,map_mul,map_add,map_sub,Complex.conj_ofReal]
  linear_combination ((u 2*conj (v 2))+(u 3*conj (v 3)))*hh

private def preCols (A B C D α β : ℂ) : Fin 4 → Vec :=
  ![![A,C,B,α*D],![A,-C,B,-(α*D)],
    ![B,β*conj α*D,-A,-(β*C)],![B,-(β*conj α*D),-A,β*C]]

private theorem preOrtho (A B C D : ℝ) (α β : ℂ)
    (ha : α*conj α=1) (hb : β*conj β=1)
    (hab : A^2+B^2=1/2) (hcd : C^2+D^2=1/2) (j l : Fin 4) :
    dot (preCols A B C D α β j) (preCols A B C D α β l)=if j=l then 1 else 0 := by
  have castHalf (u v : ℝ) (hh : u^2+v^2=1/2) : (u:ℂ)^2+(v:ℂ)^2=1/2 := by
    simpa only [Complex.ofReal_add,Complex.ofReal_pow,Complex.ofReal_div,
      Complex.ofReal_one,Complex.ofReal_ofNat] using congrArg (fun z : ℝ => (z:ℂ)) hh
  have hA := castHalf A B hab
  have hC := castHalf C D hcd
  fin_cases j <;> fin_cases l <;>
    simp (config := {decide := true}) [preCols,dot,Matrix.vecHead,Matrix.vecTail,map_mul,map_neg,Complex.conj_ofReal] <;>
    first | (solve | ring) | linear_combination hA+hC | linear_combination hA-hC
          | linear_combination hA+hC+(D:ℂ)^2*ha
          | linear_combination hA-hC-(D:ℂ)^2*ha
          | linear_combination hA+hC+(C:ℂ)^2*hb+(D:ℂ)^2*(α*conj α*hb+ha)
          | linear_combination hA-hC-(C:ℂ)^2*hb-(D:ℂ)^2*(α*conj α*hb+ha)

private theorem plusSq (r u v : ℝ) (z : ℂ) (hr : 2*r^2=1) (hz : Complex.normSq z=1) :
    Complex.normSq ((r:ℂ)*((u:ℂ)+z*(v:ℂ)))=(u^2+v^2+2*u*v*z.re)/2 := by
  rw [Complex.normSq_mul,Complex.normSq_ofReal,Complex.normSq_add,
      Complex.normSq_ofReal,Complex.normSq_mul,hz,Complex.normSq_ofReal]
  simp [Complex.mul_re,Complex.conj_re]
  linear_combination (u^2+v^2+2*u*v*z.re)/2 * hr

theorem mixedSufficient {a b c d p k : ℝ} (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hd : 0≤d)
    (ab : a+b=1/2) (cd : c+d=1/2) (hp : p^2≤4*b*d) (hk : k^2≤4*a*c) :
    Unistochastic (mixedTable a b c d p k) := by
  let A := Real.sqrt a
  let B := Real.sqrt b
  let C := Real.sqrt c
  let D := Real.sqrt d
  let r := Real.sqrt (1/2)
  have hA : A^2=a := Real.sq_sqrt ha
  have hB : B^2=b := Real.sq_sqrt hb
  have hC : C^2=c := Real.sq_sqrt hc
  have hD : D^2=d := Real.sq_sqrt hd
  have hr : 2*r^2=1 := by dsimp [r]; rw [Real.sq_sqrt (by norm_num)]; norm_num
  obtain ⟨α,hα,pr⟩ := phase (2*B*D) p (by calc
    p^2 ≤ 4*b*d := hp
    _ = (2*B*D)^2 := by rw [←hB,←hD]; ring)
  obtain ⟨β,hβ,kr⟩ := phase (2*A*C) k (by calc
    k^2 ≤ 4*a*c := hk
    _ = (2*A*C)^2 := by rw [←hA,←hC]; ring)
  have toN (u : ℂ) (hu : u*conj u=1) : Complex.normSq u=1 := by
    rw [Complex.mul_conj] at hu
    exact_mod_cast hu
  have nα := toN α hα
  have nβ := toN β hβ
  refine ⟨fun j => rotate r (preCols A B C D α β j),?_,?_⟩
  · intro j l
    rw [rotateDot r hr]
    exact preOrtho _ _ _ _ _ _ hα hβ (by linarith) (by linarith) j l
  · have ep := plusSq r B D α hr nα
    have em := plusSq r B D (-α) hr (by simpa using nα)
    have gp := plusSq r (-A) (-C) β hr nβ
    have gm := plusSq r (-A) C β hr nβ
    simp only [Complex.ofReal_neg,Complex.neg_re,neg_mul,mul_neg,
      neg_neg,neg_sq,←sub_eq_add_neg,Complex.normSq_mul,Complex.normSq_ofReal] at ep em gp gm
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [mixedTable,preCols,rotate,Matrix.vecHead,Matrix.vecTail,nα,nβ,
        sub_neg_eq_add,←sub_eq_add_neg] <;>
      linarith only [ep,em,gp,gm,hA,hB,hC,hD,pr,kr]

theorem mixedIff {a b c d p k : ℝ} (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hd : 0≤d)
    (ab : a+b=1/2) (cd : c+d=1/2) :
    Unistochastic (mixedTable a b c d p k) ↔ p^2≤4*b*d ∧ k^2≤4*a*c :=
  ⟨mixedNecessary ab cd,fun h => mixedSufficient ha hb hc hd ab cd h.1 h.2⟩

private theorem prodMix {a b v t : ℝ} (ha : 0≤a) (hb : 0≤b)
    (h : v^2≤4*a*b) (ht : 0≤t) (ht1 : t≤1) :
    (t*v)^2≤4*mix t a*mix t b := by
  have hy : 0 ≤ (1-t)/4 := by linarith
  have hprod : (t*a)*(t*b) ≤ mix t a*mix t b := by
    apply mul_le_mul <;> (try unfold mix) <;> first | positivity | linarith
  nlinarith [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr h)]

/-- Actual four-column complex-unitary star theorem, including zero entries. -/
theorem mixedStar {a b c d p k t : ℝ}
    (ab : a+b=1/2) (cd : c+d=1/2) (h : Unistochastic (mixedTable a b c d p k))
    (ht : 0≤t) (ht1 : t≤1) :
    Unistochastic (fun i j => mix t (mixedTable a b c d p k i j)) := by
  have pos (i j : Fin 4) : 0≤mixedTable a b c d p k i j := by
    obtain ⟨U,_,prob⟩ := h
    exact prob i j ▸ Complex.normSq_nonneg _
  have hA : 0≤a := pos 0 0
  have hB : 0≤b := pos 0 2
  have hC : 0≤c := pos 1 0
  have hD : 0≤d := pos 1 2
  have hshape : (fun i j => mix t (mixedTable a b c d p k i j)) =
      mixedTable (mix t a) (mix t b) (mix t c) (mix t d) (t*p) (t*k) := by
    funext i j; fin_cases i <;> fin_cases j <;> simp [mixedTable,mix] <;> ring
  rw [hshape]
  obtain ⟨h₁,h₂⟩ := mixedNecessary ab cd h
  have nn {u : ℝ} (hu : 0≤u) : 0≤mix t u := by
    unfold mix; exact add_nonneg (by linarith) (mul_nonneg ht hu)
  apply mixedSufficient (nn hA) (nn hB) (nn hC) (nn hD)
  · unfold mix; rw [show b=1/2-a by linarith]; ring
  · unfold mix; rw [show d=1/2-c by linarith]; ring
  · exact prodMix hB hD h₁ ht ht1
  · exact prodMix hA hC h₂ ht ht1

#print axioms mixedNecessary
#print axioms mixedSufficient
#print axioms mixedIff
#print axioms mixedStar
end FourState
