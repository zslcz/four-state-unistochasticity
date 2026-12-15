import Star4.Model
open Set
noncomputable section
namespace Star4.Sym
set_option maxHeartbeats 1800000

def direction (X Y : Sym) (P : ℝ) (r v : V3) (α : ℝ) (n : Plane) : ℝ :=
  hess X Y n * (quad X n-α*quad Y n) + grad P r v n * ((1-α)*cub n)

namespace Model
variable {A B : Sym} {f g r v : V3} {α : ℝ}

theorem transversal (h : Model A B f g r v) (ha : α < 1)
    (he : ∀ x, lin r x=α*lin v x) {n : Plane} (hn : grad A.det r v n ≠ 0) :
    0 ≤ direction (A.sub f) (B.sub g) A.det r v α n := by
  let X := A.sub f
  let Y := B.sub g
  let L := grad A.det r v n
  let H := hess X Y n
  let t := L/H
  have hx : n ≠ 0 := by
    rintro rfl
    simp [grad,lin] at hn
  have hh : 0 < H := h.definite hx
  have ht : H*t=L := by dsimp only [t]; field_simp [hh.ne']
  have eq : (X.shift (t • n)).det=(Y.shift (t • n)).det := by
    have e := h.expand n t
    change (Y.shift (t • n)).det-(X.shift (t • n)).det=t*(L-t*H) at e
    rw [mul_comm t H,ht,sub_self,mul_zero] at e
    exact (sub_eq_zero.mp e).symm
  have hp : 0 ≤ (X.shift (t • n)).det := h.minimum _ eq.le
  refine GeometryAudit.transverse_direction (k:=1-α) hh hn ht (sub_pos.mpr ha).le hp ?_
  have e1 : (X.shift (t • n)).det=t*(A.det*lin r n+t*(quad X n+t*cub n)) := h.first.shape n t
  have e2 : (X.shift (t • n)).det=t*(B.det*lin v n+t*(quad Y n+t*cub n)) :=
    eq.trans (h.second.shape n t)
  rw [he] at e1
  rw [← h.equal] at e2
  have hv := congrArg (fun s : ℝ => α*s) e2
  dsimp only at hv
  change (1-α)*(X.shift (t • n)).det =
    t^2*(quad X n-α*quad Y n+t*((1-α)*cub n))
  linarith only [e1,hv]

theorem all_directions (h : Model A B f g r v) (ha : α < 1)
    (he : ∀ x, lin r x=α*lin v x) (hg : ∃ n, grad A.det r v n ≠ 0) (x : Plane) :
    0 ≤ direction (A.sub f) (B.sub g) A.det r v α x := by
  by_cases hx : grad A.det r v x ≠ 0
  · exact h.transversal ha he hx
  have h0 := not_ne_iff.mp hx
  obtain ⟨n,hn⟩ := hg
  let F := fun t : ℝ => direction (A.sub f) (B.sub g) A.det r v α (x+t • n)
  have hc : Continuous F := by
    simp only [F,direction,hess,quad,cub,grad,lin,Prod.fst_add,Prod.snd_add,Prod.smul_fst,
      Prod.smul_snd,smul_eq_mul]
    poly_cont
  have hnz (t : ℝ) (ht : t ≠ 0) : 0 ≤ F t := by
    apply h.transversal ha he
    have hv : grad A.det r v (x+t • n)=grad A.det r v x+t*grad A.det r v n := by
      simp only [grad,lin,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
      ring
    rw [hv,h0,zero_add]
    exact mul_ne_zero ht hn
  simpa only [F,zero_smul,add_zero] using GeometryAudit.tangent_limit hc hnz

theorem weak_coordinates (h : Model A B f g r v) (ha : α < 1)
    (he : ∀ x, lin r x=α*lin v x) (hg : ∃ n, grad A.det r v n ≠ 0) :
    (A.sub f).a ≤ α*(B.sub g).a ∧ (A.sub f).b ≤ α*(B.sub g).b ∧
      (A.sub f).c ≤ α*(B.sub g).c := by
  have aux (n : Plane) (hn : n ≠ 0) (hc : cub n=0) :
      0 ≤ quad (A.sub f) n-α*quad (B.sub g) n := by
    have hv := h.all_directions ha he hg n
    rw [direction,hc,mul_zero,mul_zero,add_zero] at hv
    exact nonneg_of_mul_nonneg_right hv (h.definite hn)
  have hx := aux (0,1) (by simp) (by norm_num [cub])
  have hy := aux (1,0) (by simp) (by norm_num [cub])
  have hz := aux (1,-1) (by simp) (by norm_num [cub])
  simp only [quad] at hx hy hz
  exact ⟨by linarith only [hx],by linarith only [hy],by linarith only [hz]⟩

#print axioms weak_coordinates
end Model
end Star4.Sym
