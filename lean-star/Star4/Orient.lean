import Star4.Product
import Star4.Terminal
open Set ComplexConjugate
noncomputable section
namespace Star4
set_option maxHeartbeats 1000000

def rows (p : Equiv.Perm I) (B : Table) : Table := fun i j => B (p i) j
variable {B R : Table} {z : Plane} {a : ℝ}

lemma rows_mem (p : Equiv.Perm I) (hb : B ∈ feasible) : rows p B ∈ feasible := by
  obtain ⟨U,hU,rfl⟩ := hb
  refine ⟨fun i j => U (p i) j,?_,rfl⟩
  intro j k
  exact (Equiv.sum_comp p (fun i => U i j * conj (U i k))).trans (hU j k)

lemma rows_frob (p : Equiv.Perm I) (R B : Table) :
    frob (rows p R) (rows p B)=frob R B :=
  Equiv.sum_comp p (fun i => ∑ j, R i j * B i j)

lemma Marked.permute_rows (h : Marked B R) (p : Equiv.Perm I) :
    Marked (rows p B) (rows p R) := by
  have hv := h.toContact
  refine ⟨⟨rows_mem p hv.member,fun i j => hv.pos (p i) j,?_,?_⟩,?_⟩
  · change 0 < frob (rows p R) (rows p (J-B))
    rw [rows_frob]
    exact hv.toward
  · intro C hC
    have he : C=rows p (rows p.symm C) := by
      funext i j
      simp [rows]
    rw [he]
    let E := R-(rows p.symm C-B)
    change frob (rows p R) (rows p R) ≤ frob (rows p E) (rows p E)
    rw [rows_frob,rows_frob]
    exact hv.nearest _ (rows_mem p.symm hC)
  · change 0 < frob (rows p R) (rows p (sync B))
    rw [rows_frob]
    exact h.good

def posD (B : Table) : Prop := 0 < (dCol B).x ∧ 0 < (dCol B).y ∧ 0 < (dCol B).z

private def flip1 : Equiv.Perm I := (Equiv.swap 0 1).trans (Equiv.swap 2 3)
private def flip3 : Equiv.Perm I := (Equiv.swap 0 3).trans (Equiv.swap 1 2)

private lemma mass_sum (h : TableOK B) : mass B 0+mass B 1+mass B 2+mass B 3=2 := by
  have h0 := h.cols 0
  have h1 := h.cols 1
  rw [Fin.sum_univ_four] at h0 h1
  unfold mass; linarith only [h0,h1]

private lemma choose_signs (h : Witness B R z a) :
    ∃ C S, Marked C S ∧ posD C := by
  have hh := mass_sum (table_ok h.marked.toContact.member)
  have hpos := h.product
  have e1 : dCol (rows flip1 B) = ⟨(dCol B).x,-(dCol B).y,-(dCol B).z⟩ := by
    change V3.mk (mass B 1+mass B 0-1) (mass B 1+mass B 3-1) (mass B 1+mass B 2-1) = _
    simp only [dCol,weights]
    congr 1 <;> linarith only [hh]
  have e2 : dCol (rows exchange B) = ⟨-(dCol B).x,(dCol B).y,-(dCol B).z⟩ := by
    change V3.mk (mass B 2+mass B 3-1) (mass B 2+mass B 0-1) (mass B 2+mass B 1-1) = _
    simp only [dCol,weights]
    congr 1 <;> linarith only [hh]
  have e3 : dCol (rows flip3 B) = ⟨-(dCol B).x,-(dCol B).y,(dCol B).z⟩ := by
    change V3.mk (mass B 3+mass B 2-1) (mass B 3+mass B 1-1) (mass B 3+mass B 0-1) = _
    simp only [dCol,weights]
    congr 1 <;> linarith only [hh]
  rcases mul_pos_iff.mp hpos with hp|hp
  · rcases mul_pos_iff.mp hp.1 with he|he
    · exact ⟨B,R,h.marked,he.1,he.2,hp.2⟩
    · refine ⟨_,_,h.marked.permute_rows flip3,?_⟩
      rw [posD,e3]
      exact ⟨neg_pos.mpr he.1,neg_pos.mpr he.2,hp.2⟩
  · rcases mul_neg_iff.mp hp.1 with he|he
    · refine ⟨_,_,h.marked.permute_rows flip1,?_⟩
      rw [posD,e1]
      exact ⟨he.1,neg_pos.mpr he.2,neg_pos.mpr hp.2⟩
    · refine ⟨_,_,h.marked.permute_rows exchange,?_⟩
      rw [posD,e2]
      exact ⟨neg_pos.mpr he.1,he.2,neg_pos.mpr hp.2⟩

/-- Reselect a shape after changing rows. A second exchange of column pairs
    would negate all three coordinates and contradict the product theorem. -/
theorem Marked.positive_orientation (h : Marked B R) (hp : posD B) :
    ∃ z a, Witness B R z a := by
  obtain ⟨z,hz⟩ := necessary h.toContact.member
  obtain ⟨a,ha,ho⟩ := h.order hz
  rcases ho with hw|hw
  · exact ⟨z,a,h,hz,ha,hw⟩
  obtain ⟨hd,hf,hg⟩ := exchanged (table_ok h.toContact.member)
  have hp' : Plus (cols Star4.exchange B) z=Minus B z := by rw [Plus,hd]; rfl
  have hm : Minus (cols Star4.exchange B) z=Plus B z := by rw [Minus,hd]; simp [neg3,Plus]
  have h' : Witness (cols Star4.exchange B) (cols Star4.exchange R) z a := by
    refine ⟨h.exchange,?_,ha,?_⟩
    · rw [Fits,hp',hm,hf,hg]; exact Sym.joint.swap hz
    · rw [hp',hm,hf,hg]; exact hw
  have hn := h'.product
  rw [hd] at hn
  simp only [neg3] at hn
  linarith only [hn,mul_pos (mul_pos hp.1 hp.2.1) hp.2.2]

structure Oriented (B R : Table) (z : Plane) (a : ℝ) : Prop where
  witness : Witness B R z a
  positive : posD B

theorem Oriented.spec (h : Oriented B R z a) :
    Spec (Minus B z) (dCol B).x (dCol B).y (dCol B).z := by
  have ht := h.witness.marked.toContact
  have hv := mass_bounds (table_ok ht.member) ht.pos
  refine ⟨h.positive.1,h.positive.2.1,h.positive.2.2,hv.upper,?_,?_,?_,?_⟩
  all_goals simp only [Minus,neg3,pencil]; ring

theorem oriented_failure : (¬ UnitaryTarget) ↔ ∃ B R z a, Oriented B R z a := by
  constructor
  · intro hn
    obtain ⟨_,_,_,_,h⟩ := from_failure hn
    obtain ⟨C,S,hm,hp⟩ := choose_signs h
    obtain ⟨w,t,hw⟩ := hm.positive_orientation hp
    exact ⟨C,S,w,t,hw,hp⟩
  · rintro ⟨B,R,z,a,h⟩
    exact witness_iff.mpr ⟨B,R,z,a,h.witness⟩

theorem Oriented.secants (h : Oriented B R z a) {v : V3} (hv : (Minus B z).act v=gCol B) :
    ThreeGaps (Minus B z) (dCol B) v :=
  three_secants h.spec h.witness.order.right h.witness.barrier hv

#print axioms oriented_failure
#print axioms Oriented.secants
end Star4
