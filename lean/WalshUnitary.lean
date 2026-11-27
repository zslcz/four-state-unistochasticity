import PluckerWalsh
import MixedSymmetry

noncomputable section
namespace FourState.PluckerWalsh
open ComplexConjugate
set_option maxHeartbeats 1600000

abbrev Triple := Fin 3 → ℝ
private def ip (a b : Triple) := a 0*b 0+a 1*b 1+a 2*b 2
private def asGram (a b c : Triple) : SymmetricThree :=
  ⟨ip a a, ip b b, ip c c, ip b c, ip a c, ip a b⟩
private def frame (n : Fin 4 → Triple) :=
  asGram (n 0+n 1) (n 0+n 2) (n 0+n 3)

private theorem sameSym {A B : SymmetricThree} (a : A.a=B.a) (b : A.b=B.b) (c : A.c=B.c)
    (p : A.p=B.p) (q : A.q=B.q) (r : A.r=B.r) : A=B := by
  cases A; cases B; simp_all

private theorem projectedDet (u v w : Triple) :
    det (subtractOuter (asGram u v w) (-(u 2)) (-(v 2)) (-(w 2)))=0 := by
  dsimp [det,subtractOuter,asGram,ip]; ring

private theorem minorPos (u v : Triple) : 0≤ip u u*ip v v-(ip u v)^2 := by
  have id : ip u u*ip v v-(ip u v)^2 =
      (u 0*v 1-u 1*v 0)^2+(u 0*v 2-u 2*v 0)^2+(u 1*v 2-u 2*v 1)^2 := by
    dsimp [ip]; ring
  rw [id]; positivity

def wal (x y z : ℝ) : Fin 4 → ℝ :=
  ![(x+y+z)/2, (x-y-z)/2, (-x+y-z)/2, (-x-y+z)/2]

private theorem closedFrame (n : Fin 4 → Triple) (closed : n 0+n 1+n 2+n 3=0) :
    let F := frame n
    F.a+F.b+F.c = ip (n 0) (n 0)+ip (n 1) (n 1)+ip (n 2) (n 2)+ip (n 3) (n 3) ∧
    2*F.p=ip (n 0) (n 0)+ip (n 1) (n 1)-ip (n 2) (n 2)-ip (n 3) (n 3) ∧
    2*F.q=ip (n 0) (n 0)-ip (n 1) (n 1)+ip (n 2) (n 2)-ip (n 3) (n 3) ∧
    2*F.r=ip (n 0) (n 0)-ip (n 1) (n 1)-ip (n 2) (n 2)+ip (n 3) (n 3) := by
  have last : n 3= -(n 0+n 1+n 2) := by
    funext i
    have e := congrFun closed i
    simp only [Pi.add_apply, Pi.zero_apply] at e
    simp only [Pi.neg_apply,Pi.add_apply]; linarith
  dsimp [frame,asGram,ip]
  rw [last]
  simp only [Pi.add_apply,Pi.neg_apply]
  exact ⟨by ring,by ring,by ring,by ring⟩

private theorem frameShape (n : Fin 4 → Triple) (p q r sign : ℝ)
    (sg : sign=1 ∨ sign= -1) (closed : n 0+n 1+n 2+n 3=0)
    (lens : ∀ i, ip (n i) (n i)=(1/2+sign*wal p q r i)^2) :
    let F := frame n
    F.a+F.b+F.c=1+p^2+q^2+r^2 ∧
    F.p=q*r+sign*p ∧ F.q=p*r+sign*q ∧ F.r=p*q+sign*r := by
  obtain ⟨e1,e2,e3,e4⟩ := closedFrame n closed
  simp only [lens] at e1 e2 e3 e4
  rcases sg with e|e <;> subst sign <;>
    norm_num [wal] at e1 e2 e3 e4 ⊢ <;>
    exact ⟨by linarith only [e1],by linarith only [e2],by linarith only [e3],by linarith only [e4]⟩

private def bloch (a b : ℂ) : Triple :=
  ![2*(a*conj b).re,2*(a*conj b).im,Complex.normSq a-Complex.normSq b]

private theorem blochLength (a b : ℂ) :
    ip (bloch a b) (bloch a b)=(Complex.normSq a+Complex.normSq b)^2 := by
  simp [ip,bloch,Complex.normSq_apply,Complex.mul_re,Complex.mul_im]; ring

private theorem pairLength (a b c d : ℂ) :
    ip (bloch a b+bloch c d) (bloch a b+bloch c d) =
    (Complex.normSq a+Complex.normSq b-(Complex.normSq c+Complex.normSq d))^2+
      4*Complex.normSq (a*conj c+b*conj d) := by
  simp [ip,bloch,Complex.normSq_apply,Complex.mul_re,Complex.mul_im]; ring

private theorem pairUpper (a b c d : ℂ) :
    ip (bloch a b+bloch c d) (bloch a b+bloch c d) ≤
      (Complex.normSq a+Complex.normSq b+(Complex.normSq c+Complex.normSq d))^2 := by
  apply sub_nonneg.mp
  have e : (Complex.normSq a+Complex.normSq b+(Complex.normSq c+Complex.normSq d))^2-
      ip (bloch a b+bloch c d) (bloch a b+bloch c d)=4*Complex.normSq (a*d-b*c) := by
    rw [pairLength]
    simp [Complex.normSq_apply,Complex.mul_re,Complex.mul_im]; ring
  rw [e]; exact mul_nonneg (by norm_num) (Complex.normSq_nonneg _)

private theorem closedPair (u v : Vec) (huv : dot u v=0) (hn : dot u u=dot v v) :
    bloch (u 0) (v 0)+bloch (u 1) (v 1)+bloch (u 2) (v 2)+bloch (u 3) (v 3)=0 := by
  have hr := congrArg Complex.re huv
  have hi := congrArg Complex.im huv
  have hs := congrArg Complex.re hn
  simp only [dot,Complex.add_re,Complex.zero_re] at hr
  simp only [dot,Complex.add_im,Complex.zero_im] at hi
  simp only [dot,Complex.add_re,Complex.mul_conj,Complex.ofReal_re] at hs
  simp [Complex.mul_re,Complex.mul_im] at hr hi
  funext j
  fin_cases j <;> simp [bloch] <;> linarith only [hr,hi,hs]

/-- Walsh coordinates are -[p,q,r], -[h,i,j], -[k,l,m], read as columns. -/
def negativeTable (p q r h i j k l m : ℝ) : Table := fun a =>
  let s := 1/2-wal p q r a
  let f := wal (h+k) (i+l) (j+m) a
  let g := wal (h-k) (i-l) (j-m) a
  ![(s-f)/2,(s+f)/2,(1-s-g)/2,(1-s+g)/2]

private theorem incompatibleFrames (n v : Fin 4 → Triple) (p q r h i j k l m : ℝ)
    (hp : 0<p) (hq : 0<q) (hr : 0<r) (hh : 0<h) (hi : 0<i) (hj : 0<j)
    (hk : 0<k) (hl : 0<l) (hm : 0<m)
    (cn : n 0+n 1+n 2+n 3=0) (cv : v 0+v 1+v 2+v 3=0)
    (ln : ∀ a, ip (n a) (n a)=(1/2+(-1)*wal p q r a)^2)
    (lv : ∀ a, ip (v a) (v a)=(1/2+1*wal p q r a)^2)
    (zn : ∀ a, n a 2= -wal (h+k) (i+l) (j+m) a)
    (zv : ∀ a, v a 2= -wal (h-k) (i-l) (j-m) a)
    (shared : ∀ a : Fin 4, a≠0 →
      ip (n 0+n a) (n 0+n a)=ip (v 0+v a) (v 0+v a))
    (bound : ∀ a : Fin 4, a≠0 →
      (wal p q r 0-wal p q r a)^2≤ip (n 0+n a) (n 0+n a) ∧
      ip (n 0+n a) (n 0+n a)≤(1-wal p q r 0-wal p q r a)^2) : False := by
  obtain ⟨total,pn,qn,rn⟩ := frameShape n p q r (-1) (Or.inr rfl) cn ln
  obtain ⟨_,pv,qv,rv⟩ := frameShape v p q r 1 (Or.inl rfl) cv lv
  let x := (frame n).a-p^2
  let y := (frame n).b-q^2
  let z := (frame n).c-r^2
  have A : frame n=gram x y z p q r (-1) := sameSym
    (by dsimp only [x,gram]; ring) (by dsimp only [y,gram]; ring)
    (by dsimp only [z,gram]; ring) pn qn rn
  have C : frame v=gram x y z p q r 1 := sameSym
    (by dsimp only [gram,x]; rw [sub_add_cancel]; exact (shared 1 (by decide)).symm)
    (by dsimp only [gram,y]; rw [sub_add_cancel]; exact (shared 2 (by decide)).symm)
    (by dsimp only [gram,z]; rw [sub_add_cancel]; exact (shared 3 (by decide)).symm) pv qv rv
  have nRank := projectedDet (n 0+n 1) (n 0+n 2) (n 0+n 3)
  have vRank := projectedDet (v 0+v 1) (v 0+v 2) (v 0+v 3)
  change det (subtractOuter (frame n) _ _ _)=0 at nRank
  change det (subtractOuter (frame v) _ _ _)=0 at vRank
  simp only [Pi.add_apply,zn,zv] at nRank vRank
  norm_num [wal] at nRank vRank
  ring_nf at nRank vRank
  have D1 := bound 1 (by decide)
  have D2 := bound 2 (by decide)
  have D3 := bound 3 (by decide)
  change _≤(frame n).a ∧ (frame n).a≤_ at D1
  change _≤(frame n).b ∧ (frame n).b≤_ at D2
  change _≤(frame n).c ∧ (frame n).c≤_ at D3
  norm_num [wal] at D1 D2 D3
  apply excludedGram x y z p q r h i j k l m (by dsimp [x,y,z]; linarith only [total]) hp hq hr
  · dsimp [x]; nlinarith only [D1.2,hp]
  · dsimp [y]; nlinarith only [D2.2,hq]
  · dsimp [z]; nlinarith only [D3.2,hr]
  · dsimp [x]; nlinarith only [D1.1,mul_pos hq hr]
  · dsimp [y]; nlinarith only [D2.1,mul_pos hp hr]
  · dsimp [z]; nlinarith only [D3.1,mul_pos hp hq]
  · exact hh
  · exact hi
  · exact hj
  · exact hk
  · exact hl
  · exact hm
  · rw [← C]; exact minorPos (v 0+v 2) (v 0+v 3)
  · rw [← C]; exact minorPos (v 0+v 1) (v 0+v 3)
  · rw [← C]; exact minorPos (v 0+v 1) (v 0+v 2)
  · rw [← A]; convert nRank using 1
  · rw [← C]; convert vRank using 1

private theorem synthesisNorm (U : Fin 4 → Vec)
    (orth : ∀ j k, dot (U j) (U k)=if j=k then 1 else 0) (a b c d : ℂ) :
    let w := a • U 0 + b • U 1 + c • U 2 + d • U 3
    dot w w=a*conj a+b*conj b+c*conj c+d*conj d := by
  have al (u v w : Vec) : dot (u+v) w=dot u w+dot v w := by dsimp [dot]; ring
  have ar (u v w : Vec) : dot u (v+w)=dot u v+dot u w := by simp only [dot,Pi.add_apply,map_add]; ring
  have sl (z : ℂ) (u v : Vec) : dot (z • u) v=z*dot u v := by dsimp [dot]; ring
  have sr (z : ℂ) (u v : Vec) : dot u (z • v)=conj z*dot u v := by
    simp only [dot,Pi.smul_apply,smul_eq_mul,map_mul]; ring
  dsimp only
  simp only [al,ar,sl,sr,orth]
  norm_num; ring

/-- Orthonormal columns give the needed off-diagonal row orthogonality directly
    by Parseval. The prescribed table already gives row zero norm one. -/
private theorem orthRowZero (U : Fin 4 → Vec)
    (orth : ∀ j k, dot (U j) (U k)=if j=k then 1 else 0)
    (rowNorm : Complex.normSq (U 0 0)+Complex.normSq (U 1 0)+
      Complex.normSq (U 2 0)+Complex.normSq (U 3 0)=1) (i : Fin 4) (hi : i≠0) :
    U 0 i*conj (U 0 0)+U 1 i*conj (U 1 0)+U 2 i*conj (U 2 0)+U 3 i*conj (U 3 0)=0 := by
  let w := (conj (U 0 0)) • U 0+(conj (U 1 0)) • U 1+
      (conj (U 2 0)) • U 2+(conj (U 3 0)) • U 3
  have w0 : w 0=1 := by
    dsimp [w]
    simp only [mul_comm (conj _) _,Complex.mul_conj,← Complex.ofReal_add,rowNorm,Complex.ofReal_one]
  have wn : dot w w=1 := by
    have t := synthesisNorm U orth (conj (U 0 0)) (conj (U 1 0)) (conj (U 2 0)) (conj (U 3 0))
    change dot w w=_ at t
    simpa only [map_star,star_star, RingHomCompTriple.comp_apply, RingHom.id_apply,
      mul_comm (conj _) _,Complex.mul_conj,← Complex.ofReal_add,rowNorm,Complex.ofReal_one] using t
  have normsum := congrArg Complex.re wn
  simp only [dot,Complex.add_re,Complex.mul_conj,Complex.ofReal_re,Complex.one_re,w0,Complex.normSq_one] at normsum
  have zero : Complex.normSq (w i)=0 := by
    have options : ∀ a : Fin 4, a=0 ∨ a=1 ∨ a=2 ∨ a=3 := by decide
    rcases options i with e|e|e|e
    · exact False.elim (hi e)
    all_goals rw [e]; linarith only [normsum,Complex.normSq_nonneg (w 1),
      Complex.normSq_nonneg (w 2),Complex.normSq_nonneg (w 3)]
  have wi := Complex.normSq_eq_zero.mp zero
  simpa only [w,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_comm] using wi

/-- End-to-end exclusion from four orthonormal complex columns with the prescribed
    squared moduli. All nine Walsh coordinates of this table are strictly negative. -/
theorem typeIMinusEmpty (p q r h i j k l m : ℝ)
    (hp : 0<p) (hq : 0<q) (hr : 0<r) (hh : 0<h) (hi : 0<i) (hj : 0<j)
    (hk : 0<k) (hl : 0<l) (hm : 0<m) :
    ¬ Unistochastic (negativeTable p q r h i j k l m) := by
  rintro ⟨U,orth,prob⟩
  let n := fun a => bloch (U 0 a) (U 1 a)
  let v := fun a => bloch (U 2 a) (U 3 a)
  have sn (a : Fin 4) : Complex.normSq (U 0 a)+Complex.normSq (U 1 a)=1/2-wal p q r a := by
    rw [prob,prob]; simp [negativeTable]; ring
  have sv (a : Fin 4) : Complex.normSq (U 2 a)+Complex.normSq (U 3 a)=1/2+wal p q r a := by
    rw [prob,prob]; simp [negativeTable]; ring
  have rowNorm : Complex.normSq (U 0 0)+Complex.normSq (U 1 0)+Complex.normSq (U 2 0)+Complex.normSq (U 3 0)=1 := by
    linarith only [sn 0,sv 0]
  have bnd (a : Fin 4) : (wal p q r 0-wal p q r a)^2 ≤ ip (n 0+n a) (n 0+n a) ∧
      ip (n 0+n a) (n 0+n a)≤(1-wal p q r 0-wal p q r a)^2 := by
    constructor
    · dsimp only [n]; rw [pairLength,sn,sn]
      nlinarith only [Complex.normSq_nonneg (U 0 0*conj (U 0 a)+U 1 0*conj (U 1 a))]
    · have u := pairUpper (U 0 0) (U 1 0) (U 0 a) (U 1 a)
      rw [sn,sn] at u
      exact u.trans_eq (by ring)
  apply incompatibleFrames n v p q r h i j k l m hp hq hr hh hi hj hk hl hm
  · exact closedPair _ _ (by simpa using orth 0 1) (by simp only [orth,if_true])
  · exact closedPair _ _ (by simpa using orth 2 3) (by simp only [orth,if_true])
  · intro a; dsimp only [n]; rw [blochLength,sn]; ring
  · intro a; dsimp only [v]; rw [blochLength,sv]; ring
  · intro a; change Complex.normSq _-Complex.normSq _=_
    rw [prob,prob]; simp [negativeTable]; ring
  · intro a; change Complex.normSq _-Complex.normSq _=_
    rw [prob,prob]; simp [negativeTable]; ring
  · intro a ha
    have ort := orthRowZero U orth rowNorm a ha
    have eq : U 2 a*conj (U 2 0)+U 3 a*conj (U 3 0)= -(U 0 a*conj (U 0 0)+U 1 a*conj (U 1 0)) := by
      linear_combination ort
    have ec := congrArg (fun z : ℂ => conj z) eq
    simp only [map_add,map_mul,map_neg,RingHomCompTriple.comp_apply,RingHom.id_apply] at ec
    have same : Complex.normSq (U 2 0*conj (U 2 a)+U 3 0*conj (U 3 a)) =
        Complex.normSq (U 0 0*conj (U 0 a)+U 1 0*conj (U 1 a)) := by
      simpa only [mul_comm,Complex.normSq_neg] using congrArg Complex.normSq ec
    dsimp only [n,v]; rw [pairLength,pairLength,sn,sn,sv,sv,same]; ring
  · exact fun a _ => bnd a

def blockSum (T : Table) (a b : Fin 4) := T 0 0+T 0 b+T a 0+T a b

/-- The direct block-sum version for a chosen reference cell (labelled zero),
    with the row and column totals of the bistochastic table explicit. -/
theorem someBlockAtLeastOne (T : Table)
    (rows : ∀ i, T i 0+T i 1+T i 2+T i 3=1)
    (cols : ∀ j, T 0 j+T 1 j+T 2 j+T 3 j=1) (realized : Unistochastic T) :
    ∃ i j : Fin 4, i≠0 ∧ j≠0 ∧ 1≤blockSum T i j := by
  by_contra! allSmall
  let q := fun i j => 1-blockSum T i j
  have pos (i j : Fin 4) (hi : i≠0) (hj : j≠0) : 0<q i j :=
    sub_pos.mpr (allSmall i j hi hj)
  let S := negativeTable (q 1 1) (q 2 1) (q 3 1) (q 1 2) (q 2 2) (q 3 2)
      (q 1 3) (q 2 3) (q 3 3)
  have same : T=S := by
    funext i j
    have options : ∀ z : Fin 4, z=0 ∨ z=1 ∨ z=2 ∨ z=3 := by decide
    rcases options i with rfl|rfl|rfl|rfl <;> rcases options j with rfl|rfl|rfl|rfl <;>
      norm_num [S,negativeTable,wal,q,blockSum] <;>
      linarith only [rows 0,rows 1,rows 2,rows 3,cols 0,cols 1,cols 2,cols 3]
  apply typeIMinusEmpty _ _ _ _ _ _ _ _ _ (pos 1 1 (by decide) (by decide))
      (pos 2 1 (by decide) (by decide)) (pos 3 1 (by decide) (by decide))
      (pos 1 2 (by decide) (by decide)) (pos 2 2 (by decide) (by decide))
      (pos 3 2 (by decide) (by decide)) (pos 1 3 (by decide) (by decide))
      (pos 2 3 (by decide) (by decide)) (pos 3 3 (by decide) (by decide))
  change Unistochastic S
  rw [← same]
  exact realized

#print axioms typeIMinusEmpty
#print axioms someBlockAtLeastOne

private theorem sumFourPerm {α : Type*} [AddCommMonoid α] (e : Equiv.Perm (Fin 4))
    (f : Fin 4 → α) : f (e 0)+f (e 1)+f (e 2)+f (e 3)=f 0+f 1+f 2+f 3 := by
  have eq := Equiv.sum_comp e f
  simpa [Fin.sum_univ_succ,add_assoc] using eq

/-- Every reference cell of a bistochastic table made of unitary moduli
    lies in a two-by-two block of mass at least one. -/
theorem blockThroughEveryCell (T : Table)
    (rows : ∀ i, T i 0+T i 1+T i 2+T i 3=1)
    (cols : ∀ j, T 0 j+T 1 j+T 2 j+T 3 j=1) (realized : Unistochastic T)
    (r c : Fin 4) : ∃ i j : Fin 4, i≠r ∧ j≠c ∧ 1≤T r c+T r j+T i c+T i j := by
  let R := Equiv.swap (0 : Fin 4) r
  let C := Equiv.swap (0 : Fin 4) c
  have r0 : R 0=r := Equiv.swap_apply_left _ _
  have c0 : C 0=c := Equiv.swap_apply_left _ _
  let B := fun i j => T (R i) (C j)
  have br (i : Fin 4) : B i 0+B i 1+B i 2+B i 3=1 :=
    (sumFourPerm C (T (R i))).trans (rows (R i))
  have bc (j : Fin 4) : B 0 j+B 1 j+B 2 j+B 3 j=1 :=
    (sumFourPerm R (fun i => T i (C j))).trans (cols (C j))
  have bu : Unistochastic B := by
    obtain ⟨U,unit,prob⟩ := realized
    refine ⟨fun j i => U (C j) (R i),?_,fun i j => prob (R i) (C j)⟩
    intro j k
    have e := sumFourPerm R (fun i => U (C j) i*conj (U (C k) i))
    change dot (fun i => U (C j) (R i)) (fun i => U (C k) (R i))=dot (U (C j)) (U (C k)) at e
    exact e.trans (by simpa only [Equiv.apply_eq_iff_eq] using unit (C j) (C k))
  obtain ⟨i,j,hi,hj,b⟩ := someBlockAtLeastOne B br bc bu
  refine ⟨R i,C j,?_,?_,?_⟩
  · rw [← r0]; exact fun eq => hi (R.injective eq)
  · rw [← c0]; exact fun eq => hj (C.injective eq)
  · simpa only [blockSum,B,r0,c0] using b

#print axioms blockThroughEveryCell

end FourState.PluckerWalsh
