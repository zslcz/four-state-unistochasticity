import Star4.Variation
open Set Filter Topology
noncomputable section
namespace Star4
set_option maxHeartbeats 1700000

def curve (d : V3) (z n : Plane) (k t : ℝ) :=
  pencil (scale (1+t*k) d) (z+t • n)
def vel (d : V3) (n : Plane) (k : ℝ) := Sym.mk
  (n.1+2*k*d.x^2) (n.2+2*k*d.y^2) (-n.1-n.2+2*k*d.z^2)
  (k*(2*d.y*d.z+d.x)) (k*(2*d.x*d.z+d.y)) (k*(2*d.x*d.y+d.z))

lemma curve_zero (d : V3) (z n : Plane) (k : ℝ) :
    curve d z n k 0=pencil d z := by simp [curve,scale]

lemma curve_jet (d : V3) (z n : Plane) (k : ℝ) :
    Sym.Jet (curve d z n k) (vel d n k) := by
  have h := hasDerivAt_id' (0:ℝ)
  have e := (h.mul_const k).const_add 1
  have f := (h.mul_const n.1).const_add z.1
  have g := (h.mul_const n.2).const_add z.2
  have a := e.mul_const d.x
  have b := e.mul_const d.y
  have c := e.mul_const d.z
  constructor
  · convert f.add (a.pow 2) using 1
    norm_num [vel]; ring
  · convert g.add (b.pow 2) using 1
    norm_num [vel]; ring
  · convert ((f.const_sub 1).sub g).add (c.pow 2) using 1
    norm_num [vel]; ring
  · convert (b.mul c).add a using 1
    norm_num [vel]; ring
  · convert (a.mul c).add b using 1
    norm_num [vel]; ring
  · convert (a.mul b).add c using 1
    norm_num [vel]; ring

def slope (d r : V3) := 2*(d.dot r)^2+2*(d.x*r.y*r.z+d.y*r.x*r.z+d.z*r.x*r.y)

theorem vel_form (d r : V3) (n : Plane) (k : ℝ) :
    (vel d n k).form r=Sym.lin r n+k*slope d r := by
  simp only [vel,Sym.form,Sym.lin,slope,V3.dot]; ring

structure Balance (B R : Table) (r v : V3) : Prop where
  horizontal : ∀ n : Plane, beta B R*Sym.lin r n = (beta B R-gamma R B)*Sym.lin v n
  radial : 2*(gamma R B-eta B R) = beta B R*slope (dCol B) r+
    (gamma R B-beta B R)*slope (neg3 (dCol B)) v

variable {B R : Table} {z : Plane} {r v : V3}
theorem moved_fit (B : Table) (z n : Plane) (k t u w : ℝ)
    (hx : ((curve (dCol B) z n k t).sub (scale u (fCol B))).PSD ∧
          ((curve (dCol B) z n k t).sub (scale u (fCol B))).det=0)
    (hy : ((curve (neg3 (dCol B)) z n k t).sub (scale w (gCol B))).PSD ∧
          ((curve (neg3 (dCol B)) z n k t).sub (scale w (gCol B))).det=0) :
    Fits (vary B (t*k) u w) 1 (z+t • n) := by
  obtain ⟨he,hf,hg⟩ := vary_coords B (t*k) u w
  have hn : neg3 (scale (1+t*k) (dCol B))=scale (1+t*k) (neg3 (dCol B)) := by
    simp [neg3,scale]
  simp only [Fits,Sym.joint,Sym.region,mem_inter_iff,mem_setOf_eq,Sym.shift_zero,
    Plus,Minus,he,hf,hg,hn]
  exact ⟨⟨hx.1,hy.1⟩,hx.2,hy.2⟩

theorem balance (h : Marked B R) (hr : Sym.Kernel (Plus B z) (fCol B) r)
    (hv : Sym.Kernel (Minus B z) (gCol B) v) : Balance B R r v := by
  have H (n : Plane) (k : ℝ) :
      k*(gamma R B-eta B R)=
      ((Sym.lin r n+k*slope (dCol B) r)/2)*beta B R+
      ((Sym.lin v n+k*slope (neg3 (dCol B)) v)/2)*(gamma R B-beta B R) := by
    have h1 : Sym.Kernel (curve (dCol B) z n k 0) (fCol B) r := by
      rw [curve_zero]; exact hr
    have h2 : Sym.Kernel (curve (neg3 (dCol B)) z n k 0) (gCol B) v := by
      rw [curve_zero]; exact hv
    obtain ⟨u,hu,du,eu⟩ := (curve_jet _ _ _ _).scaled h1
    obtain ⟨w,hw,dw,ew⟩ := (curve_jet _ _ _ _).scaled h2
    rw [vel_form] at du dw
    apply normal_variation h k _ _ du dw hu hw
    filter_upwards [eu,ew] with t ht he
    exact ⟨_,moved_fit B z n k t (u t) (w t) ht he⟩
  constructor
  · intro n
    linarith only [H n 0]
  · have hh := H 0 1
    have e (x : V3) : Sym.lin x 0=0 := by simp [Sym.lin]
    rw [e,e] at hh
    linarith only [hh]

#print axioms balance
end Star4
