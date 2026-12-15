import Star4.Normalize
noncomputable section
namespace Star4
open Sym
set_option maxHeartbeats 3000000

lemma ell_coordinates (d r s : V3) (z : Plane) (μ : ℝ) :
    let A := pencil d z
    let M := pencil (neg3 d) z
    let F := A.act r
    let G := M.act s
    ell d r s M.a μ=F.x^2-G.x^2-M.a*diffNorm d r s μ ∧
    ell d.cyc r.cyc s.cyc M.b μ=F.y^2-G.y^2-M.b*diffNorm d r s μ ∧
    ell d.cyc.cyc r.cyc.cyc s.cyc.cyc M.c μ=F.z^2-G.z^2-M.c*diffNorm d r s μ := by
  simp only [ell,pencil,neg3,Sym.act,diffNorm,crossL,V3.cyc,V3.dot]
  refine ⟨?_,?_,?_⟩ <;> ring

theorem contact_weak {B : Table} {z : Plane} {r v : V3} {μ t α : ℝ}
    (hr : Kernel (Plus B z) (fCol B) r) (hv : Kernel (Minus B z) (gCol B) v)
    (ht : t^2=α) (hd : diffNorm (dCol B) r (scale t v) μ=1-α)
    (hw : let X := (Plus B z).sub (fCol B)
          let Y := (Minus B z).sub (gCol B)
          X.a ≤ α*Y.a ∧ X.b ≤ α*Y.b ∧ X.c ≤ α*Y.c) :
    Weak (Minus B z) (dCol B) r (scale t v) μ := by
  have hh := ell_coordinates (dCol B) r (scale t v) z μ
  have hm : (Minus B z).act (scale t v)=scale t (gCol B) := by rw [scale_act,hv.act]
  have hf := hr.act
  dsimp only at hh
  unfold Plus at hf
  unfold Minus at hm
  rw [hf,hm,hd] at hh
  simp only [scale,mul_pow,ht] at hh
  have ha : (Plus B z).a=(Minus B z).a := by simp [Plus,Minus,pencil,neg3]
  have hb : (Plus B z).b=(Minus B z).b := by simp [Plus,Minus,pencil,neg3]
  have hc : (Plus B z).c=(Minus B z).c := by simp [Plus,Minus,pencil,neg3]
  simp only [Sym.sub,block,update,one_pow,neg_one_mul,ha,hb,hc] at hw
  unfold Minus at hw
  constructor
  · unfold Minus scale
    rw [hh.1]
    linarith only [hw.1]
  · unfold Minus scale
    rw [hh.2.1]
    linarith only [hw.2.1]
  · unfold Minus scale
    rw [hh.2.2]
    linarith only [hw.2.2]

lemma slope_diff (d r s : V3) (μ : ℝ) :
    slope d r-slope (neg3 d) s=2*(diffNorm d r s μ-(μ+crossL d r s)) := by
  simp only [slope,V3.dot,neg3,diffNorm,crossL]; ring

lemma scaled_slope (d v : V3) (t : ℝ) : slope d (scale t v)=t^2*slope d v := by
  simp only [scale,slope,V3.dot]; ring

lemma radial_identity {a b γ η m n L : ℝ}
    (e : b*a=b-γ) (f : 2*(γ-η)=b*m+(γ-b)*n) (g : m-a*n=2*((1-a)-L)) :
    b*L=η := by
  have h1 := congrArg (fun x : ℝ => b*x) g
  have h2 := congrArg (fun x : ℝ => x*n) e
  dsimp only at h1 h2
  linarith only [e,f,h1,h2]

theorem radial_positive {B R : Table} {r v : V3} {μ t α : ℝ}
    (hb : 0 < beta B R) (hη : 0 < eta B R)
    (he : beta B R*α=beta B R-gamma R B) (hf : Balance B R r v)
    (ht : t^2=α) (hd : diffNorm (dCol B) r (scale t v) μ=1-α) :
    0 < μ+crossL (dCol B) r (scale t v) := by
  have hh := slope_diff (dCol B) r (scale t v) μ
  rw [scaled_slope,ht,hd] at hh
  exact pos_of_mul_pos_right ((radial_identity he hf.radial hh).symm ▸ hη :
      0 < beta B R*(μ+crossL (dCol B) r (scale t v))) hb.le

#print axioms contact_weak
#print axioms radial_positive
end Star4
