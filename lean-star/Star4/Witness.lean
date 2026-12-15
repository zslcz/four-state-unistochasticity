import Star4.Bridge
noncomputable section
open Set
namespace Star4

def exchange : Equiv.Perm I := (Equiv.swap 0 2).trans (Equiv.swap 1 3)

variable {B R : Table} {z : Plane} {a : ℝ}

lemma Marked.exchange (h : Marked B R) :
    Marked (cols Star4.exchange B) (cols Star4.exchange R) := by
  have comm : ∀ j, Star4.exchange (partner j)=partner (Star4.exchange j) := by decide
  have he : sync (cols Star4.exchange B)=cols Star4.exchange (sync B) := by
    funext i j
    simp [sync,cols,comm]
  refine ⟨h.toContact.permute _,?_⟩
  rw [gamma,he,cols_frob]
  exact h.good

lemma exchanged (h : TableOK B) :
    dCol (cols exchange B)=neg3 (dCol B) ∧
    fCol (cols exchange B)=gCol B ∧ gCol (cols exchange B)=fCol B := by
  have hv : ∀ i, mass (cols exchange B) i=1-mass B i := by
    intro i
    have hh := h.rows i
    rw [Fin.sum_univ_four] at hh
    change B i 2+B i 3 = 1-(B i 0+B i 1)
    linarith only [hh]
  refine ⟨?_,rfl,rfl⟩
  simp only [dCol,weights,hv,neg3]
  congr 1 <;> ring

/-- All data here follow from failure alone, not from a separately
    postulated boundary condition. The orientation is fixed for both (7)
    and (19). The normal is kept in the original 4 by 4 coordinates. -/
structure Witness (B R : Table) (z : Plane) (a : ℝ) : Prop where
  marked : Marked B R
  fits : Fits B 1 z
  interval : a ∈ Ico (0:ℝ) 1
  order : Sym.Ordered (Plus B z) (Minus B z) (fCol B) (gCol B) a

theorem from_failure (hn : ¬ UnitaryTarget) : ∃ B R z a, Witness B R z a := by
  obtain ⟨B,R,h⟩ := failure_iff_marked.mp hn
  obtain ⟨z,hz⟩ := necessary h.toContact.member
  obtain ⟨a,ha,ho⟩ := h.order hz
  rcases ho with hv|hv
  · exact ⟨B,R,z,a,h,hz,ha,hv⟩
  obtain ⟨hd,hf,hg⟩ := exchanged (table_ok h.toContact.member)
  have hp : Plus (cols exchange B) z=Minus B z := by rw [Plus,hd]; rfl
  have hm : Minus (cols exchange B) z=Plus B z := by
    rw [Minus,hd]
    simp [neg3,Plus]
  refine ⟨cols exchange B,cols exchange R,z,a,h.exchange,?_,ha,?_⟩
  · rw [Fits,hp,hm,hf,hg]
    exact Sym.joint.swap hz
  · rw [hp,hm,hf,hg]; exact hv

theorem witness_iff : (¬ UnitaryTarget) ↔ ∃ B R z a, Witness B R z a :=
  ⟨from_failure,by rintro ⟨B,R,z,a,h⟩; exact failure_iff_marked.mpr ⟨B,R,h.marked⟩⟩

theorem Witness.boundary (h : Witness B R z a) {x : Plane}
    (hx : x ∈ frontier (Plus B z).region) :
    0 ≤ (Plus B z).coeff (fCol B) x ∧
      (Plus B z).coeff (fCol B) x < (Minus B z).coeff (gCol B) x :=
  h.order.strict x hx

theorem Witness.inclusion (h : Witness B R z a) :
    ((Minus B z).block (gCol B) 1).region ⊆ ((Plus B z).block (fCol B) 1).region :=
  h.order.last

#print axioms from_failure
#print axioms witness_iff
end Star4
