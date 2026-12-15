import Star4.Jet
open Set Filter Topology
noncomputable section
namespace Star4
set_option maxHeartbeats 1200000

def front (B : Table) : Table := fun i j => if j=0 ∨ j=1 then sync B i j else 0
def back (B : Table) : Table := sync B - front B
def rad (B : Table) : Table := B-J+sync B
def vary (B : Table) (k u w : ℝ) : Table :=
  B+k • rad B+(1-u) • front B+(1-w) • back B
def beta (B R : Table) := frob R (front B)
def eta (B R : Table) := frob R (J-B)

variable {B R : Table}

private theorem sync_rows (B : Table) (i : I) : ∑ j, sync B i j=0 := by
  norm_num [Fin.sum_univ_four,sync,partner]; ring
private theorem front_rows (B : Table) (i : I) : ∑ j, front B i j=0 := by
  simp only [Fin.sum_univ_four,front,if_pos,show (2:I) ≠ 0 by decide,show (2:I) ≠ 1 by decide,
    show (3:I) ≠ 0 by decide,show (3:I) ≠ 1 by decide,or_self,if_false,true_or,or_true,sync]
  change (B i 1-B i 0)/2+(B i 0-B i 1)/2+0+0=0
  ring

theorem vary_ok (h : TableOK B) {k u w : ℝ} (hp : Positive (vary B k u w)) :
    TableOK (vary B k u w) := by
  have hs (j : I) : ∑ i, sync B i j = 0 := by
    simp only [sync,← Finset.sum_div,Finset.sum_sub_distrib,h.cols]
    ring
  have hf (j : I) : ∑ i, front B i j=0 := by
    by_cases he : j=0 ∨ j=1
    · simp only [front,if_pos he,hs]
    · simp [front,he]
  refine ⟨fun i j => (hp i j).le,?_,?_⟩
  · intro i
    have hj : ∑ j, J i j=1 := by norm_num [Fin.sum_univ_four,J]
    simp only [vary,rad,back,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
      Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,sync_rows,front_rows,hj,h.rows]
    ring
  · intro j
    have hj : ∑ i, J i j=1 := by norm_num [Fin.sum_univ_four,J]
    simp only [vary,rad,back,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
      Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,hs,hf,hj,h.cols]
    ring

theorem vary_coords (B : Table) (k u w : ℝ) :
    dCol (vary B k u w)=scale (1+k) (dCol B) ∧
    fCol (vary B k u w)=scale u (fCol B) ∧
    gCol (vary B k u w)=scale w (gCol B) := by
  have hr (i : I) :
      mass (vary B k u w) i=mass B i+k*(mass B i-1/2) ∧
      diff (vary B k u w) 0 1 i=u*diff B 0 1 i ∧
      diff (vary B k u w) 2 3 i=w*diff B 2 3 i := by
    simp only [mass,diff,vary,front,back,rad,sync,Pi.add_apply,Pi.sub_apply,
      Pi.smul_apply,smul_eq_mul,J,
      show partner 0=1 by decide,show partner 1=0 by decide,show partner 2=3 by decide,
      show partner 3=2 by decide,show (2:I) ≠ 0 by decide,show (2:I) ≠ 1 by decide,
      show (3:I) ≠ 0 by decide,show (3:I) ≠ 1 by decide,true_or,or_true,or_self,if_false,if_true]
    refine ⟨?_,?_,?_⟩ <;> ring
  refine ⟨?_,?_,?_⟩
  · simp only [dCol,weights,scale,fun i => (hr i).1]
    congr 1 <;> ring
  · simp [fCol,lift3,scale,mul_add,fun i => (hr i).2.1]
  · simp [gCol,lift3,scale,mul_add,fun i => (hr i).2.2]

theorem normal_variation (h : Marked B R) (k u' w' : ℝ) {u w : ℝ → ℝ}
    (hu : HasDerivAt u u' 0) (hw : HasDerivAt w w' 0)
    (hu0 : u 0=1) (hw0 : w 0=1)
    (hfit : ∀ᶠ t in 𝓝 (0:ℝ), ∃ z, Fits (vary B (t*k) (u t) (w t)) 1 z) :
    k*(gamma R B-eta B R)=u'*beta B R+w'*(gamma R B-beta B R) := by
  let C := fun t => vary B (t*k) (u t) (w t)
  let V := k • rad B+(-u') • front B+(-w') • back B
  have he : C 0=B := by simp [C,vary,hu0,hw0]
  have hd (i j : I) : HasDerivAt (fun t => C t i j) (V i j) 0 := by
    have ht := (((hasDerivAt_const (0:ℝ) (B i j)).add
      (((hasDerivAt_id' (0:ℝ)).mul_const k).mul_const (rad B i j))).add
      ((hu.const_sub 1).mul_const (front B i j))).add
      ((hw.const_sub 1).mul_const (back B i j))
    simpa only [C,vary,V,Pi.add_apply,Pi.smul_apply,smul_eq_mul,one_mul,zero_add] using ht
  have hp : ∀ᶠ t in 𝓝 (0:ℝ), Positive (C t) := by
    unfold Positive
    rw [Filter.eventually_all]
    intro i
    rw [Filter.eventually_all]
    intro j
    apply continuousAt_const.eventually_lt (hd i j).continuousAt
    rw [he]
    exact h.toContact.pos i j
  have hc : ∀ᶠ t in 𝓝 (0:ℝ), C t ∈ feasible := by
    filter_upwards [hp,hfit] with t ht hf
    exact (realization _).mpr ⟨vary_ok (table_ok h.toContact.member) ht,hf⟩
  have hz := h.toContact.tangent hc he hd
  simp only [V,rad,back,frob_sum,frob_sub,frob_scale] at hz
  unfold gamma eta beta
  rw [frob_sub]
  linarith only [hz]

#print axioms normal_variation
end Star4
