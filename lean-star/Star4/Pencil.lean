import Star4.Cut
import Star4.RankOne
import Star4.Region
open Set
noncomputable section
namespace Star4.Sym
set_option maxHeartbeats 1600000

def coeff (A : Sym) (f : V3) (z : Plane) := (A.shift z).adj.form f
def joint (A B : Sym) (f g : V3) (u : ℝ) (z : Plane) : Prop :=
  z ∈ (A.block f u).region ∩ (B.block g u).region ∧
  ((A.block f u).shift z).det=0 ∧ ((B.block g u).shift z).det=0
def common (A B : Sym) := ∀ z, (A.shift z).det=(B.shift z).det

variable {A B : Sym} {f g : V3} {z : Plane} {u : ℝ}

theorem commute (A : Sym) (f : V3) (u : ℝ) (z : Plane) :
    (A.block f u).shift z=(A.shift z).block f u := by
  simp only [shift,block,update]
  congr 1 <;> ring

theorem region_mono (h : z ∈ (A.block f 1).region) (hu : u ∈ Ioo (0:ℝ) 1) :
    z ∈ (A.block f u).region := by
  change ((A.block f 1).shift z).PSD at h
  change ((A.block f u).shift z).PSD
  rw [commute] at h ⊢
  intro x
  have he := h x
  rw [block_form,one_pow,one_mul] at he
  rw [block_form]
  linarith only [he,mul_nonneg (mul_pos (sub_pos.mpr hu.2)
    (add_pos zero_lt_one hu.1)).le (sq_nonneg (f.dot x))]

theorem region_sub (A : Sym) (f : V3) (u : ℝ) : (A.block f u).region ⊆ A.region := by
  intro z hz
  change ((A.block f u).shift z).PSD at hz
  rw [commute] at hz
  exact full_psd hz

lemma eq_region_aux (ha : A.PD) (hb : B.PD) (hs : common A B) :
    A.region ⊆ B.region := by
  intro x hx
  by_contra hn
  have h0 : x ≠ 0 := by rintro rfl; exact hn (interior_subset (body hb).center)
  obtain ⟨t,ht,hf⟩ := (body hb).hit h0
  have hm := (body hb).front_mem hf
  have ht1 : t < 1 := by
    have ho : x ∉ interior B.region := fun hi => hn (interior_subset hi)
    refine lt_of_le_of_ne ((body hb).outside ho ht hm) ?_
    rintro rfl
    rw [one_smul] at hm
    exact hn hm
  have hi := (body ha).shrink_mem hx ht.le ht1
  have he := (strict_of_interior ha hi).leading.2.2
  rw [hs] at he
  exact hf.2 ((interior_iff hb hm).mpr he)

theorem equal_region (ha : A.PD) (hb : B.PD) (hs : common A B) :
    A.region = B.region :=
  Subset.antisymm (eq_region_aux ha hb hs) (eq_region_aux hb ha (fun z => (hs z).symm))

theorem coeff_poly (A : Sym) (f : V3) (w : Plane) :
    ∃ l h : ℝ, ∀ t : ℝ, A.coeff f (t • w)= A.adj.form f + t*(l+h*t) := by
  let x := w.1
  let y := w.2
  refine ⟨(y*A.c-A.b*(x+y))*f.x^2 + (x*A.c-A.a*(x+y))*f.y^2 +
    (x*A.b+A.a*y)*f.z^2 + 2*(-x*A.p*f.y*f.z-y*A.q*f.x*f.z+(x+y)*A.r*f.x*f.y),
    -y*(x+y)*f.x^2-x*(x+y)*f.y^2+x*y*f.z^2,fun t => ?_⟩
  simp only [coeff,shift,adj,form,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,x,y]
  ring

theorem coeff_cont (A : Sym) (f : V3) : Continuous (A.coeff f) := by
  change Continuous (fun z => (A.shift z).adj.form f)
  simp only [shift,adj,form]
  poly_cont

lemma center_data (h : joint A B f g 1 0) :
    (A.block f 1).PSD ∧ (B.block g 1).PSD ∧
      A.det=A.adj.form f ∧ B.det=B.adj.form g := by
  rcases h with ⟨⟨ha,hb⟩,hu,hv⟩
  change ((A.block f 1).shift 0).PSD at ha
  change ((B.block g 1).shift 0).PSD at hb
  simp only [shift_zero,det_block,one_pow,one_mul,sub_eq_zero] at ha hb hu hv
  exact ⟨ha,hb,hu,hv⟩

theorem regular (hs : common A B) (h : joint A B f g 1 0)
    (hu : u ∈ Ioo (0:ℝ) 1) (bad : ∀ z, ¬ joint A B f g u z) : A.PD ∧ B.PD := by
  obtain ⟨ha,hb,he,hf⟩ := center_data h
  have eq := hs 0
  rw [shift_zero,shift_zero] at eq
  have hd : 0 < A.det := by
    refine lt_of_le_of_ne (full_psd ha).det_nn ?_
    intro hn
    apply bad 0
    refine ⟨⟨region_mono h.1.1 hu,region_mono h.1.2 hu⟩,?_,?_⟩
    · rw [shift_zero,det_block,← he,← hn,mul_zero,sub_zero]
    · rw [shift_zero,det_block,← hf,← eq,← hn,mul_zero,sub_zero]
  exact ⟨(full_psd ha).pd hd,(full_psd hb).pd (eq ▸ hd)⟩

theorem make_cut (hs : common A B) (h : joint A B f g 1 0)
    (hu : u ∈ Ioo (0:ℝ) 1) (bad : ∀ z, ¬ joint A B f g u z) :
    Cut (A.block f u).region (B.block g u).region
      (fun z => (A.shift z).det) (A.coeff f) (B.coeff g) u := by
  obtain ⟨ha,hb,he,hf⟩ := center_data h
  obtain ⟨pa,pb⟩ := regular hs h hu bad
  have xa := block_pd pa ha hu
  have xb := block_pd pb hb hu
  have ex (z : Plane) : ((A.block f u).shift z).det=(A.shift z).det-u^2*A.coeff f z := by
    rw [commute,det_block]; rfl
  have ey (z : Plane) : ((B.block g u).shift z).det=(A.shift z).det-u^2*B.coeff g z := by
    rw [commute,det_block,hs z]; rfl
  refine ⟨body xa,body xb,hu.1,(A.coeff_cont f).sub (B.coeff_cont g),?_,?_,?_,?_,?_,?_⟩
  · intro x
    obtain ⟨l,k,h1⟩ := A.coeff_poly f x
    obtain ⟨s,t,h2⟩ := B.coeff_poly g x
    have eq := hs 0
    rw [shift_zero,shift_zero] at eq
    refine ⟨l-s,k-t,fun r => ?_⟩
    simp only [h1 r,h2 r,← he,← hf,eq]
    ring
  · intro z hz; rw [← ex]; exact PSD.det_nn hz
  · intro z hz; rw [← ey]; exact PSD.det_nn hz
  · intro z hz; rw [← ex]; exact interior_iff xa hz
  · intro z hz; rw [← ey]; exact interior_iff xb hz
  · intro z hz hh
    apply bad z
    exact ⟨hz,(ex z).trans hh.1,(ey z).trans hh.2⟩

#print axioms equal_region
#print axioms make_cut
end Star4.Sym
