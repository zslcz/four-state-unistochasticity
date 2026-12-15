import Star4.Realization
import Star4.Pair
noncomputable section
open Set
namespace Star4
set_option maxHeartbeats 1200000

variable {B R : Table} {u : ℝ}

lemma shrink_val (B : Table) (u : ℝ) (i j : I) :
    shrink B u i j = ((1+u)/2)*B i j + ((1-u)/2)*B i (partner j) := by
  simp only [shrink,sync,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem TableOK.shrink_ok (h : TableOK B) (hu : u ∈ Icc (0:ℝ) 1) : TableOK (shrink B u) := by
  constructor
  · intro i j
    rw [shrink_val]
    exact add_nonneg (mul_nonneg (div_nonneg (add_nonneg zero_le_one hu.1) zero_le_two) (h.nn _ _))
      (mul_nonneg (div_nonneg (sub_nonneg.mpr hu.2) zero_le_two) (h.nn _ _))
  · intro i
    have hi := h.rows i
    rw [Fin.sum_univ_four] at hi ⊢
    simp only [shrink_val]
    change (1+u)/2*B i 0+(1-u)/2*B i 1+((1+u)/2*B i 1+(1-u)/2*B i 0)+
      ((1+u)/2*B i 2+(1-u)/2*B i 3)+((1+u)/2*B i 3+(1-u)/2*B i 2) = 1
    linarith only [hi]
  · intro j
    simp only [shrink_val,Finset.sum_add_distrib,← Finset.mul_sum,h.cols]
    ring

def scale (u : ℝ) (v : V3) := V3.mk (u*v.x) (u*v.y) (u*v.z)

theorem shrink_weights (B : Table) (u : ℝ) :
    dCol (shrink B u)=dCol B ∧ fCol (shrink B u)=scale u (fCol B) ∧
    gCol (shrink B u)=scale u (gCol B) := by
  have hm : mass (shrink B u)=mass B := by
    funext i
    norm_num [mass,shrink_val,partner]
    ring
  have ha (i : I) : diff (shrink B u) 0 1 i=u*diff B 0 1 i := by
    norm_num [diff,shrink_val,partner]; ring
  have hb (i : I) : diff (shrink B u) 2 3 i=u*diff B 2 3 i := by
    norm_num [diff,shrink_val,partner]; ring
  exact ⟨congrArg weights hm,by simp [fCol,lift3,scale,ha,mul_add],
    by simp [gCol,lift3,scale,hb,mul_add]⟩

lemma scale_block (m : Sym) (u : ℝ) (v : V3) : m.block (scale u v) 1=m.block v u := by
  simp only [scale,Sym.block,Sym.update]
  congr 1 <;> ring

theorem shrink_fits (B : Table) (u : ℝ) (z : Plane) :
    Fits (shrink B u) 1 z ↔ Fits B u z := by
  obtain ⟨ha,hb,hc⟩ := shrink_weights B u
  simp only [Fits,Plus,Minus,Sym.joint,ha,hb,hc,scale_block]

theorem realization_scaled (h : TableOK B) (hu : u ∈ Icc (0:ℝ) 1) (z : Plane) :
    shrink B u ∈ feasible ↔
      ∃ w : Plane, Sym.joint (Plus B z) (Minus B z) (fCol B) (gCol B) u w := by
  rw [realization, and_iff_right (h.shrink_ok hu)]
  constructor
  · rintro ⟨x,hx⟩
    refine ⟨x-z,?_⟩
    rw [recenter,add_sub_cancel,← shrink_fits]
    exact hx
  · rintro ⟨w,hw⟩
    exact ⟨z+w,(shrink_fits B u _).mpr ((recenter B u z w).mp hw)⟩

theorem Marked.order (h : Marked B R) {z : Plane} (hz : Fits B 1 z) :
    ∃ a ∈ Ico (0:ℝ) 1, Sym.Ordered (Plus B z) (Minus B z) (fCol B) (gCol B) a ∨
      Sym.Ordered (Minus B z) (Plus B z) (gCol B) (fCol B) a := by
  obtain ⟨a,ha,hno⟩ := h.forbidden
  refine ⟨a,ha,Sym.separation (common_det B z) hz ha ?_⟩
  intro u hu x hx
  have ht : u ∈ Icc (0:ℝ) 1 := ⟨ha.1.trans hu.1.le,hu.2.le⟩
  exact hno u hu ((realization_scaled (table_ok h.toContact.member) ht z).mpr ⟨x,hx⟩)

#print axioms realization_scaled
#print axioms Marked.order
end Star4
