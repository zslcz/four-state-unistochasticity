import GeneralSigns
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace FourState.PluckerWalsh
open Set

/-- Coordinates p,q,r denote entries 23, 13, 12, respectively. -/
structure SymmetricThree where
  a : ℝ
  b : ℝ
  c : ℝ
  p : ℝ
  q : ℝ
  r : ℝ

def det (A : SymmetricThree) : ℝ :=
  A.a*A.b*A.c + 2*A.p*A.q*A.r - A.a*A.p^2 - A.b*A.q^2 - A.c*A.r^2

def adj (A : SymmetricThree) : SymmetricThree :=
  ⟨A.b*A.c-A.p^2, A.a*A.c-A.q^2, A.a*A.b-A.r^2,
   A.q*A.r-A.a*A.p, A.r*A.p-A.b*A.q, A.p*A.q-A.c*A.r⟩

def quad (A : SymmetricThree) (x y z : ℝ) : ℝ :=
  A.a*x^2+A.b*y^2+A.c*z^2+2*(A.p*y*z+A.q*x*z+A.r*x*y)

def subtractOuter (A : SymmetricThree) (x y z : ℝ) : SymmetricThree :=
  ⟨A.a-x^2,A.b-y^2,A.c-z^2,A.p-y*z,A.q-x*z,A.r-x*y⟩

def gram (x y z p q r sign : ℝ) : SymmetricThree :=
  ⟨x+p^2,y+q^2,z+r^2,q*r+sign*p,p*r+sign*q,p*q+sign*r⟩

theorem rankOneDet (A : SymmetricThree) (x y z : ℝ) :
    det (subtractOuter A x y z) = det A - quad (adj A) x y z := by
  dsimp [det, subtractOuter, quad, adj]; ring

theorem detDifference (x y z p q r : ℝ) :
    det (gram x y z p q r (-1)) - det (gram x y z p q r 1) =
      4*p*q*r*(x+y+z-1) := by
  dsimp [det,gram]; ring

private theorem diagonalTerm (A C h k gap : ℝ)
    (hc : 0 ≤ C) (hh : 0 < h) (hk : 0 < k) (hg : 0 < gap) (e : A-C=gap) :
    C*(h-k)^2 < A*(h+k)^2 := by
  have id : A*(h+k)^2 - C*(h-k)^2 =
      gap*(h+k)^2 + 4*C*h*k := by rw [← e]; ring
  apply sub_pos.mp
  rw [id]
  exact add_pos_of_pos_of_nonneg (mul_pos hg (sq_pos_of_pos (add_pos hh hk))) (by positivity)

private theorem mixedTerm (A C L R h k v w : ℝ)
    (hL : 0 ≤ L) (hR : 0 ≤ R) (hh : 0 ≤ h) (hk : 0 ≤ k)
    (hv : 0 ≤ v) (hw : 0 ≤ w) (ea : A=L+R) (ec : C=L-R) :
    C*(h-k)*(v-w) ≤ A*(h+k)*(v+w) := by
  have id : A*(h+k)*(v+w)-C*(h-k)*(v-w) =
      2*L*(h*w+k*v)+2*R*(h*v+k*w) := by rw [ea,ec]; ring
  exact sub_nonneg.mp (id ▸ (show 0 ≤ 2*L*(h*w+k*v)+2*R*(h*v+k*w) by positivity))

private theorem cofactorPair (x p q r h k v w : ℝ)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hx : x ≤ 1)
    (he : q^2+r^2 ≤ x+p^2)
    (hh : 0 ≤ h) (hk : 0 ≤ k) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    ((p*r+q)*(p*q+r)-(x+p^2)*(q*r+p))*(h-k)*(v-w) ≤
    ((p*r-q)*(p*q-r)-(x+p^2)*(q*r-p))*(h+k)*(v+w) := by
  apply mixedTerm _ _ (q*r*(1-x)) (p*((x+p^2)-(q^2+r^2))) _ _ _ _
  · exact mul_nonneg (mul_nonneg hq hr) (sub_nonneg.mpr hx)
  · exact mul_nonneg hp (sub_nonneg.mpr he)
  · exact hh
  · exact hk
  · exact hv
  · exact hw
  · ring
  · ring

/-- The incompatibility of the two necessary rank conditions in the open negative
    Walsh chamber, including singular three-dimensional Gram matrices. -/
theorem excludedGram (x y z p q r h i j k l m : ℝ)
    (tr : x+y+z=1) (hp : 0<p) (hq : 0<q) (hr : 0<r)
    (hx : x≤1) (hy : y≤1) (hz : z≤1)
    (ex : q^2+r^2≤x+p^2) (ey : p^2+r^2≤y+q^2) (ez : p^2+q^2≤z+r^2)
    (hh : 0<h) (hi : 0<i) (hj : 0<j) (hk : 0<k) (hl : 0<l) (hm : 0<m)
    (c1 : 0≤(adj (gram x y z p q r 1)).a)
    (c2 : 0≤(adj (gram x y z p q r 1)).b)
    (c3 : 0≤(adj (gram x y z p q r 1)).c)
    (first : det (subtractOuter (gram x y z p q r (-1)) (h+k) (i+l) (j+m))=0)
    (second : det (subtractOuter (gram x y z p q r 1) (h-k) (i-l) (j-m))=0) :
    False := by
  let A := adj (gram x y z p q r (-1))
  let C := adj (gram x y z p q r 1)
  have gap : 0<4*p*q*r := by positivity
  have d1 := diagonalTerm A.a C.a h k _ c1 hh hk gap (by dsimp [A,C,adj,gram]; ring)
  have d2 := diagonalTerm A.b C.b i l _ c2 hi hl gap (by dsimp [A,C,adj,gram]; ring)
  have d3 := diagonalTerm A.c C.c j m _ c3 hj hm gap (by dsimp [A,C,adj,gram]; ring)
  have p1 : C.p*(i-l)*(j-m) ≤ A.p*(i+l)*(j+m) := by
    convert cofactorPair x p q r i l j m hp.le hq.le hr.le hx ex hi.le hl.le hj.le hm.le using 1 <;>
      dsimp [A,C,adj,gram] <;> ring
  have p2 : C.q*(h-k)*(j-m) ≤ A.q*(h+k)*(j+m) := by
    convert cofactorPair y q p r h k j m hq.le hp.le hr.le hy ey hh.le hk.le hj.le hm.le using 1 <;>
      dsimp [A,C,adj,gram] <;> ring
  have p3 : C.r*(h-k)*(i-l) ≤ A.r*(h+k)*(i+l) := by
    convert cofactorPair z r p q h k i l hr.le hp.le hq.le hz ez hh.le hk.le hi.le hl.le using 1 <;>
      dsimp [A,C,adj,gram] <;> ring
  have strict : quad C (h-k) (i-l) (j-m) < quad A (h+k) (i+l) (j+m) := by
    unfold quad; linarith only [d1,d2,d3,p1,p2,p3]
  have eq := detDifference x y z p q r
  rw [tr,sub_self,mul_zero] at eq
  rw [rankOneDet] at first second
  change det _ - quad A _ _ _ = 0 at first
  change det _ - quad C _ _ _ = 0 at second
  linarith only [eq,first,second,strict]

/-- Determinant of the derivative of (4vw,4uw,4uv). -/
theorem quadraticJacobian (u v w : ℝ) :
    det ⟨0,0,0,4*u,4*v,4*w⟩ = 128*u*v*w := by dsimp [det]; ring

/-- After rescaling the most negative component to -1, solve the common
    weight normalization before any pole. Includes ties for the first pole. -/
theorem reciprocalPath (a b c k l t : ℝ)
    (ha : 0<a) (hb : 0≤b) (hc : 0≤c) (total : a+b+c=1)
    (hk : -1≤k) (hl : -1≤l) (ht : 0<t) (ht1 : t≤1) :
    ∃ x : ℝ, 0≤x ∧ x<1 ∧ 0<1+x*k ∧ 0<1+x*l ∧
      t^2*a/(1-x)+t^2*b/(1+x*k)+t^2*c/(1+x*l)=1 := by
  let e := 1-t^2*a/2
  have atmost : t^2*a ≤ 1 := (mul_le_mul (show t^2≤1 by nlinarith) (show a≤1 by linarith)
      ha.le zero_le_one).trans_eq (one_mul 1)
  have he : 0≤e := by dsimp [e]; linarith only [atmost]
  have he1 : e<1 := by dsimp [e]; nlinarith only [mul_pos (sq_pos_of_pos ht) ha]
  have den (x z : ℝ) (hx : x ∈ Icc 0 e) (hz : -1≤z) : 0<1+x*z := by
    have upper : x<1 := lt_of_le_of_lt hx.2 he1
    nlinarith only [upper, mul_nonneg hx.1 (show 0≤1+z by linarith only [hz])]
  let f := fun x : ℝ => t^2*a/(1-x)+t^2*b/(1+x*k)+t^2*c/(1+x*l)
  have cf : ContinuousOn f (Icc 0 e) := by
    apply ContinuousOn.add
    · apply ContinuousOn.add
      · exact continuousOn_const.div (continuousOn_const.sub continuousOn_id)
          (fun x hx => ne_of_gt (sub_pos.mpr (lt_of_le_of_lt hx.2 he1)))
      · exact continuousOn_const.div (continuousOn_const.add (continuousOn_id.mul continuousOn_const))
          (fun x hx => (den x k hx hk).ne')
    · exact continuousOn_const.div (continuousOn_const.add (continuousOn_id.mul continuousOn_const))
        (fun x hx => (den x l hx hl).ne')
  have lo : f 0 ≤ 1 := by
    simp only [f,sub_zero,zero_mul,add_zero,div_one]
    calc t^2*a+t^2*b+t^2*c = t^2*(a+b+c) := by ring
         _ ≤ 1 := by rw [total,mul_one]; nlinarith
  have hE : e ∈ Icc 0 e := ⟨he,le_rfl⟩
  have first : t^2*a/(1-e)=2 := by
    apply (div_eq_iff (sub_pos.mpr he1).ne').mpr
    dsimp [e]; ring
  have top : 1≤f e := by
    dsimp [f]; rw [first]
    linarith only [div_nonneg (mul_nonneg (sq_nonneg t) hb) (den e k hE hk).le,
                   div_nonneg (mul_nonneg (sq_nonneg t) hc) (den e l hE hl).le]
  obtain ⟨x,hx,fx⟩ := intermediate_value_Icc he cf (show 1∈Icc (f 0) (f e) from ⟨lo,top⟩)
  exact ⟨x,hx.1,lt_of_le_of_lt hx.2 he1,den x k hx hk,den x l hx hl,fx⟩

#print axioms rankOneDet
#print axioms detDifference
#print axioms excludedGram
#print axioms quadraticJacobian
#print axioms reciprocalPath
end FourState.PluckerWalsh
