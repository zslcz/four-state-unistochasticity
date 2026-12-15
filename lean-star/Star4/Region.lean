import Star4.PSD
open Set
noncomputable section
namespace Star4
set_option maxHeartbeats 850000

macro "poly_cont" : tactic =>
  `(tactic| repeat' first | exact continuous_const | exact continuous_id | exact continuous_fst | exact continuous_snd | apply Continuous.add | apply Continuous.sub | apply Continuous.mul | apply Continuous.neg | apply Continuous.pow)

namespace Sym
def shift (m : Sym) (z : Plane) : Sym :=
  ⟨m.a+z.1,m.b+z.2,m.c-z.1-z.2,m.p,m.q,m.r⟩
def region (m : Sym) : Set Plane := {z | (m.shift z).PSD}

variable {m : Sym}
@[simp] theorem shift_zero (m : Sym) : m.shift 0=m := by simp [shift]

lemma form_shift (m : Sym) (z : Plane) (v : V3) :
    (m.shift z).form v = m.form v + z.1*(v.x^2-v.z^2)+z.2*(v.y^2-v.z^2) := by
  simp only [form,shift]
  ring

theorem compact (m : Sym) : IsCompact m.region := by
  have hc : IsClosed m.region := by
    unfold region PSD
    simp only [setOf_forall]
    apply isClosed_iInter
    intro v
    apply isClosed_le continuous_const
    simp only [form_shift]
    poly_cont
  let L := (-m.a,-m.b)
  let U := (m.c+m.b,m.c+m.a)
  apply (isCompact_Icc (a:=L) (b:=U)).of_isClosed_subset hc
  intro z hm
  obtain ⟨h1,h2,h3⟩ := PSD.diag (m:=m.shift z) hm
  simp only [shift] at h1 h2 h3
  change (-m.a ≤ z.1 ∧ -m.b ≤ z.2) ∧ z.1 ≤ m.c+m.b ∧ z.2 ≤ m.c+m.a
  refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> linarith only [h1,h2,h3]

theorem convex (m : Sym) : Convex ℝ m.region := by
  intro x hx y hy a b ha hb hab v
  have hp := mul_nonneg ha (hx v)
  have hq := mul_nonneg hb (hy v)
  simp only [form_shift,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at hp hq ⊢
  linarith only [hp,hq,congrArg (fun w : ℝ => w*m.form v) hab]

theorem open_pd (m : Sym) : IsOpen {z | (m.shift z).PD} := by
  have he : {z | (m.shift z).PD} =
      {z | 0 < (m.shift z).a} ∩
        ({z | 0 < (m.shift z).minor} ∩ {z | 0 < (m.shift z).det}) := by
    ext z
    exact ⟨fun h => PD.leading h,fun h => sylvester h.1 h.2.1 h.2.2⟩
  rw [he]
  refine IsOpen.inter (isOpen_lt continuous_const ?_)
    (IsOpen.inter (isOpen_lt continuous_const ?_) (isOpen_lt continuous_const ?_))
  all_goals simp only [shift,minor,det]
  all_goals poly_cont

lemma inside {z : Plane} (hp : (m.shift z).PD) : z ∈ interior m.region :=
  interior_maximal (fun _ h => PD.psd h) (open_pd m) hp

theorem body (h : m.PD) : Body m.region :=
  ⟨m.compact,m.convex,inside (by rw [shift_zero]; exact h)⟩

theorem strict_of_interior (h : m.PD) {z : Plane} (hi : z ∈ interior m.region) :
    (m.shift z).PD := by
  let f := fun t : ℝ => t • z
  have hc : Continuous f := continuous_id.smul continuous_const
  have he : (1:ℝ) ∈ f ⁻¹' interior m.region := show f 1 ∈ interior m.region by simpa [f] using hi
  obtain ⟨a,b,hb,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    ((isOpen_interior.preimage hc).mem_nhds he)
  obtain ⟨t,ht,ht'⟩ := exists_between hb.2
  have hh : (m.shift (t • z)).PSD :=
    interior_subset (show f t ∈ interior m.region from sub ⟨hb.1.trans ht,ht'⟩)
  intro v hv
  have hm := hh v
  have hl := mul_pos (sub_pos.mpr ht) (h v hv)
  apply pos_of_mul_pos_right _ (le_trans zero_le_one ht.le)
  simp only [form_shift,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at hm ⊢
  linarith only [hm,hl]

theorem interior_iff (h : m.PD) {z : Plane} (hm : z ∈ m.region) :
    z ∈ interior m.region ↔ 0 < (m.shift z).det :=
  ⟨fun hi => (strict_of_interior h hi).leading.2.2,
   fun hp => inside (PSD.pd hm hp)⟩

#print axioms compact
#print axioms body
#print axioms interior_iff
end Sym
end Star4
