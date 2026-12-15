import Star4.Balance
open Set Filter Topology
noncomputable section
namespace Star4
set_option maxHeartbeats 1100000
namespace Sym
def MinLaw (X Y : Sym) := ∀ x : Plane,
  (X.shift x).det ≤ (Y.shift x).det → 0 ≤ (X.shift x).det
variable {A B : Sym} {f g : V3} {z : Plane} {a : ℝ}

lemma order_diff (h : common A B) (f g : V3) (x : Plane) :
    ((B.sub g).shift x).det-((A.sub f).shift x).det = A.coeff f x-B.coeff g x := by
  rw [sub,sub,commute,commute,det_block,det_block,h x]
  unfold coeff; ring

lemma from_order (h : common A B) (hw : joint A B f g 1 0) (ha : a ∈ Ico (0:ℝ) 1)
    (bad : Excluded A B f g a) {z : Plane} (hz : z ∈ frontier A.region)
    (hs : A.coeff f z < B.coeff g z) : MinLaw (A.sub f) (B.sub g) := by
  intro x hx
  have hpos : B.coeff g x ≤ A.coeff f x := sub_nonneg.mp
    ((order_diff h f g x) ▸ sub_nonneg.mpr hx :
      0 ≤ A.coeff f x - B.coeff g x)
  have hm : x ∈ (A.block f 1).region := by
    apply limit_block ha.2
    intro u hu
    have hp : u ∈ Ioo (0:ℝ) 1 := ⟨ha.1.trans_lt hu.1,hu.2⟩
    have hc := make_cut h hw hp (bad u hu)
    have hsub : (A.block f u).region ∩ (B.block g u).region ⊆ A.region :=
      fun _ he => region_sub A f u he.1
    rcases hc.dichotomy with ht|ht
    · by_contra hn
      exact (not_lt.mpr hpos) (ht.1 x (fun h' => hn (interior_subset h').1))
    · exact False.elim ((not_lt.mpr hs.le) (ht.1 _ (fun h' => hz.2 (interior_mono hsub h'))))
  exact PSD.det_nn hm

def hess (X Y : Sym) (n : Plane) := quad X n - quad Y n
def grad (P : ℝ) (r v : V3) (n : Plane) := P*(lin v n-lin r n)

variable {r v : V3}
structure Model (A B : Sym) (f g r v : V3) : Prop where
  first : A.Kernel f r
  second : B.Kernel g v
  shared : common A B
  boundary : ∀ z ∈ frontier A.region, A.coeff f z < B.coeff g z
  minimum : MinLaw (A.sub f) (B.sub g)

namespace Model

lemma equal (h : Model A B f g r v) : A.det=B.det := by simpa only [shift_zero] using h.shared 0

theorem expand (h : Model A B f g r v) (n : Plane) (t : ℝ) :
    ((B.sub g).shift (t • n)).det - ((A.sub f).shift (t • n)).det =
      t*(grad A.det r v n-t*hess (A.sub f) (B.sub g) n) := by
  rw [h.first.shape,h.second.shape,← h.equal]
  unfold grad hess
  ring

theorem definite (h : Model A B f g r v) {n : Plane} (hn : n ≠ 0) : 0 < hess (A.sub f) (B.sub g) n := by
  have bk := body h.first.pd
  obtain ⟨a,ha,ha'⟩ := bk.hit (neg_ne_zero.mpr hn)
  obtain ⟨b,hb,hb'⟩ := bk.hit hn
  have neg (t : ℝ) (ht : t • n ∈ frontier A.region) :
      t*(grad A.det r v n + (-hess (A.sub f) (B.sub g) n)*t) < 0 := by
    have hd := sub_neg.mpr (h.boundary _ ht)
    rw [← order_diff h.shared,h.expand] at hd
    linarith only [hd]
  have hl := neg (-a) (by rw [neg_smul,← smul_neg]; exact ha')
  have he := GeometryAudit.outside_cut (neg_neg_of_pos ha) hb hl (neg b hb') (le_refl b)
  exact neg_neg_iff_pos.mp he.1

/-- If the second determinant decreases, the difference cannot increase. -/
theorem gradient (h : Model A B f g r v) {n : Plane} (hn : lin v n < 0) : grad A.det r v n ≤ 0 := by
  by_contra! hg
  let H := hess (A.sub f) (B.sub g) n
  let F := fun t : ℝ => grad A.det r v n-t*H
  let G := fun t : ℝ => B.det*lin v n+t*(quad (B.sub g) n+t*cub n)
  have hf : Continuous F := by dsimp only [F]; poly_cont
  have hg' : Continuous G := by dsimp only [G]; poly_cont
  have hf0 : 0 < F 0 := by simpa [F] using hg
  have hg0 : G 0 < 0 := by simpa [G] using mul_neg_of_pos_of_neg h.second.pd.leading.2.2 hn
  have hx : {t | 0 < F t} ∩ {t | G t < 0} ∈ 𝓝 (0:ℝ) :=
    inter_mem ((isOpen_lt continuous_const hf).mem_nhds hf0)
      ((isOpen_lt hg' continuous_const).mem_nhds hg0)
  obtain ⟨l,u,hlu,hu⟩ := mem_nhds_iff_exists_Ioo_subset.mp hx
  obtain ⟨t,ht,hlt⟩ := exists_between hlu.2
  obtain ⟨he,hg1⟩ := hu ⟨hlu.1.trans ht,hlt⟩
  have hxy := mul_pos ht (show 0 < F t from he)
  change 0 < t*(grad A.det r v n-t*hess (A.sub f) (B.sub g) n) at hxy
  rw [← h.expand] at hxy
  have hneg := mul_neg_of_pos_of_neg ht (show G t < 0 from hg1)
  have hy : ((B.sub g).shift (t • n)).det < 0 := by rw [h.second.shape]; exact hneg
  have hle := (sub_pos.mp hxy).le
  exact (not_lt.mpr ((h.minimum _ hle).trans hle)) hy
end Model
end Sym

theorem Oriented.model {B R : Table} {z : Plane} {a : ℝ} (h : Oriented B R z a)
    {r v : V3} (hr : Sym.Kernel (Plus B z) (fCol B) r)
    (hv : Sym.Kernel (Minus B z) (gCol B) v) :
    Sym.Model (Plus B z) (Minus B z) (fCol B) (gCol B) r v := by
  have hw := h.witness
  refine ⟨hr,hv,common_det B z,fun _ hx => (hw.boundary hx).2,?_⟩
  obtain ⟨t,_,ht⟩ := (Sym.body hr.pd).hit (x:=((1,0) : Plane)) (by simp)
  obtain ⟨b,hb,he⟩ := hw.marked.forbidden
  refine Sym.from_order (common_det B z) hw.fits hb ?_ ht (hw.boundary ht).2
  intro u hu x hx
  exact he _ hu ((realization_scaled (table_ok hw.marked.toContact.member)
    ⟨hb.1.trans hu.1.le,hu.2.le⟩ z).mpr ⟨x,hx⟩)

#print axioms Oriented.model
#print axioms Sym.Model.gradient
end Star4
