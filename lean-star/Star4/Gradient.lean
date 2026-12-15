import Star4.Model
noncomputable section
namespace Star4
open Sym
set_option maxHeartbeats 1400000

lemma Kernel_null {m : Sym} {f r : V3} (h : m.Kernel f r) : (m.sub f).form r=0 := by
  rw [Sym.sub,block_form,← h.act,V3.comm,form_act,h.norm]
  ring

lemma null_direction {B : Table} (h : TableOK B) (z : Plane) :
    ((Minus B z).sub (gCol B)).form ⟨1,1,1⟩ = 16*B 0 2*B 0 3 := by
  have hd : 1-((dCol B).x+(dCol B).y+(dCol B).z)=2*(B 0 2+B 0 3) := by
    have hr := h.rows 0
    have h0 := h.cols 0
    have h1 := h.cols 1
    rw [Fin.sum_univ_four] at hr h0 h1
    simp only [dCol,weights,mass]
    linarith only [hr,h0,h1]
  have hg : (gCol B).x+(gCol B).y+(gCol B).z=2*(B 0 2-B 0 3) := by
    have h2 := h.cols 2
    have h3 := h.cols 3
    rw [Fin.sum_univ_four] at h2 h3
    simp only [gCol,lift3,diff]
    linarith only [h2,h3]
  rw [Sym.sub,block_form]
  have hh : (Minus B z).form ⟨1,1,1⟩=(1-((dCol B).x+(dCol B).y+(dCol B).z))^2 := by
    simp only [Minus,pencil,neg3,form]; ring
  rw [hh,hd]
  simp only [V3.dot,mul_one,hg]
  ring

private lemma same_value {x y : ℝ} (hp : 0 < x*y) (he : x^2=y^2) : x=y := by
  have h : (x-y)*(x+y)=0 := by linarith only [he]
  rcases mul_eq_zero.mp h with hh|hh
  · exact sub_eq_zero.mp hh
  · have hi := congrArg (fun a : ℝ => a*x) hh
    dsimp only at hi
    linarith only [hi,hp,sq_nonneg x]

namespace Oriented
variable {B R : Table} {z : Plane} {a : ℝ} {r v : V3}
theorem descent (h : Oriented B R z a) (hv : Kernel (Minus B z) (gCol B) v) :
    ∃ n, lin v n < 0 := by
  by_contra! hn
  have e1 : v.x^2=v.z^2 := by
    have h1 := hn (1,0)
    have h2 := hn (-1,0)
    simp only [lin] at h1 h2
    linarith only [h1,h2]
  have e2 : v.y^2=v.z^2 := by
    have h1 := hn (0,1)
    have h2 := hn (0,-1)
    simp only [lin] at h1 h2
    linarith only [h1,h2]
  have hg := h.secants hv.act
  have hs := h.spec
  have hx := hg.y.product hs.hb hs.hc hs.ha
  have hy := hg.x.product hs.ha hs.hb hs.hc
  have ex := same_value hx e1.symm
  have ey := same_value hy e2
  have hz : v.z ≠ 0 := left_ne_zero_of_mul hx.ne'
  have he (m : Sym) : m.form v=v.z^2*m.form ⟨1,1,1⟩ := by
    simp only [form,← ex,ey]; ring
  have hh := Kernel_null hv
  have hc := h.witness.marked.toContact
  rw [he,null_direction (table_ok hc.member)] at hh
  exact (mul_pos (sq_pos_of_ne_zero hz)
    (mul_pos (mul_pos (by norm_num : (0:ℝ)<16) (hc.pos _ _)) (hc.pos _ _))).ne' hh

theorem multiplier (h : Oriented B R z a)
    (hr : Kernel (Plus B z) (fCol B) r) (hv : Kernel (Minus B z) (gCol B) v) :
    0 < beta B R ∧ ∃ α : ℝ, α < 1 ∧ beta B R*α=beta B R-gamma R B ∧
      (∀ n, lin r n=α*lin v n) ∧ (∃ n, grad (Plus B z).det r v n ≠ 0) := by
  obtain ⟨n,hn⟩ := h.descent hv
  have hm := h.model hr hv
  have hg := hm.gradient hn
  unfold grad at hg
  have hs : lin v n - lin r n ≤ 0 :=
    nonpos_of_mul_nonpos_right hg hr.pd.leading.2.2
  have he := (balance h.witness.marked hr hv).horizontal
  have hp : 0 < beta B R := by
    by_contra! hb
    linarith only [he n,mul_neg_of_pos_of_neg h.witness.marked.good hn,
      mul_nonneg_of_nonpos_of_nonpos hb hs]
  let α := (beta B R-gamma R B)/beta B R
  have ea : beta B R*α=beta B R-gamma R B := by dsimp only [α]; field_simp [hp.ne']
  have ha : α < 1 := by
    apply (div_lt_iff hp).mpr
    linarith only [h.witness.marked.good]
  have hh (x : Plane) : lin r x=α*lin v x := by
    apply mul_left_cancel₀ hp.ne'
    rw [he,← mul_assoc,ea]
  refine ⟨hp,α,ha,ea,hh,n,?_⟩
  unfold grad
  rw [hh,← one_sub_mul]
  exact mul_ne_zero hr.pd.leading.2.2.ne' (mul_ne_zero (sub_pos.mpr ha).ne' hn.ne)

#print axioms multiplier
end Oriented
end Star4
