import Star4.Complete
import Star4.Walsh
import Star4.Spin
import Mathlib.Tactic.Choose
noncomputable section
open ComplexConjugate Set
namespace Star4
set_option maxHeartbeats 1700000
variable {B : Table} {U : Amp} {z : Plane}

structure First (B : Table) (U : Amp) (z : Plane) : Prop where
  ortho : Ortho U
  c0 : ∀ i, born U i 0 = B i 0
  c1 : ∀ i, born U i 1 = B i 1
  shape : shapeU U 0 1=z

theorem realize_first {p q : V3} (h : TableOK B) (he : gram p q (fCol B)=Plus B z) :
    ∃ U, First B U z := by
  have hs (i : I) := spin (h.nn i 0) (h.nn i 1) (first_frame h he i)
  choose a b ha hb hx hy using hs
  have ea : ip a a=1 := by
    rw [ip_self]
    have he' : energy a=1 := by simp only [energy,ha,h.cols 0]
    rw [he',Complex.ofReal_one]
  have eb : ip b b=1 := by
    rw [ip_self]
    have he' : energy b=1 := by simp only [energy,hb,h.cols 1]
    rw [he',Complex.ofReal_one]
  have eab : ip a b=0 := by
    unfold ip
    rw [Fin.sum_univ_four]
    apply Complex.ext
    · simp only [Complex.add_re,Complex.zero_re]
      have hp := walsh_closed p
      unfold Closed at hp
      linarith only [hp,hx 0,hx 1,hx 2,hx 3]
    · simp only [Complex.add_im,Complex.zero_im]
      have hq := walsh_closed q
      unfold Closed at hq
      linarith only [hq,hy 0,hy 1,hy 2,hy 3]
  obtain ⟨c,d,hu⟩ := complete ea eb eab
  let V := four a b c d
  have h0 : ∀ i, born V i 0=B i 0 := ha
  have h1 : ∀ i, born V i 1=B i 1 := hb
  refine ⟨V,hu,h0,h1,?_⟩
  have hP : realPart V 0 1=walsh p := funext hx
  have hQ : imagPart V 0 1=walsh q := funext hy
  have hd : diff (born V) 0 1=diff B 0 1 := by funext i; simp only [diff,h0,h1]
  have hw : massOf (born V) 0 1=mass B := by funext i; simp only [massOf,mass,h0,h1]
  unfold shapeU
  rw [hP,hQ,unlift,unlift,hd,hw]
  change shapeOf p q (fCol B) (dCol B)=z
  unfold shapeOf
  rw [he]
  simp [Plus,pencil]

lemma complement_gram (h : First B U z) :
    gram (lift3 (realPart U 2 3)) (lift3 (imagPart U 2 3)) (gCol (born U))=Minus B z := by
  have hb := shape_frame (bloch_frame h.ortho (j:=2) (k:=3) (by decide))
  change pencil (weights (massOf (born U) 2 3)) (shapeU U 2 3) = _ at hb
  have hd : dCol (born U)=dCol B := by
    have hm : mass (born U)=mass B := by funext i; simp only [mass,h.c0,h.c1]
    rw [dCol,dCol,hm]
  rw [weights_complement h.ortho,hd,← shared_shape h.ortho,h.shape] at hb
  exact hb.symm

lemma rotate_last {p q : V3} (hu : First B U z) (hb : TableOK B)
    (h : gram p q (gCol B)=Minus B z) : B ∈ feasible := by
  obtain ⟨e,he,ex,ey,ez⟩ := axis (h.trans (complement_gram hu).symm)
  obtain ⟨V,hv,ha,hb',hd⟩ := turn hu.ortho he
  have e0 : ∀ i, born V i 0=B i 0 := by
    intro i
    exact (congrArg Complex.normSq (ha i)).trans (hu.c0 i)
  have e1 : ∀ i, born V i 1=B i 1 := by
    intro i
    exact (congrArg Complex.normSq (hb' i)).trans (hu.c1 i)
  have hdiff : diff (born V) 2 3=diff B 2 3 := by
    apply lift_inj ((table_ok (B:=born V) ⟨V,hv,rfl⟩).closed _ _) (hb.closed _ _)
    simp only [gCol,lift3] at ex ey ez
    simp only [lift3,hd,V3.mk.injEq]
    exact ⟨by linarith only [ex],by linarith only [ey],by linarith only [ez]⟩
  refine ⟨V,hv,?_⟩
  funext i j
  have hV := row_norm (B:=born V) ⟨V,hv,rfl⟩ i
  have hB := hb.rows i
  rw [Fin.sum_univ_four,e0,e1] at hV
  rw [Fin.sum_univ_four] at hB
  have ht := congrFun hdiff i
  simp only [diff] at ht
  have cases4 : ∀ k : I, k=0 ∨ k=1 ∨ k=2 ∨ k=3 := by decide
  rcases cases4 j with rfl|rfl|rfl|rfl
  · exact e0 i
  · exact e1 i
  · linarith only [hV,hB,ht]
  · linarith only [hV,hB,ht]

/-- The two column pairs are realized by one and the same unitary. -/
theorem sufficient (hb : TableOK B) (h : Fits B 1 z) : B ∈ feasible := by
  simp only [Fits,Sym.joint,Sym.region,mem_inter_iff,mem_setOf_eq,Sym.shift_zero] at h
  obtain ⟨p,q,hp⟩ := lift_block h.1.1 h.2.1
  obtain ⟨s,t,hs⟩ := lift_block h.1.2 h.2.2
  obtain ⟨V,hV⟩ := realize_first hb hp
  exact rotate_last hV hb hs

theorem realization (B : Table) :
    B ∈ feasible ↔ TableOK B ∧ ∃ z, Fits B 1 z := by
  exact ⟨fun h => ⟨table_ok h,necessary h⟩,
    by rintro ⟨h,z,hz⟩; exact sufficient h hz⟩

#print axioms realize_first
#print axioms sufficient
#print axioms realization
end Star4
