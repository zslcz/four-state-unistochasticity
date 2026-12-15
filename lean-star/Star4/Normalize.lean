import Star4.Gradient
import Star4.Direction
import Star4.Terminal

noncomputable section
namespace Star4
open Sym
set_option maxHeartbeats 1800000

/-- The coefficient of the second squared kernel cannot vanish or be negative.
The two residual Gram matrices are semidefinite, and the first has nonzero adjugate. -/
theorem positive_multiplier {A B : Sym} {f g r : V3} {α : ℝ} (hr : Kernel A f r)
    (hx : (A.sub f).PSD) (hy : (B.sub g).PSD)
    (hw : (A.sub f).a ≤ α*(B.sub g).a ∧ (A.sub f).b ≤ α*(B.sub g).b ∧
      (A.sub f).c ≤ α*(B.sub g).c) : 0 < α := by
  by_contra! hn
  have xa := le_antisymm (hw.1.trans (mul_nonpos_of_nonpos_of_nonneg hn hy.diag.1)) hx.diag.1
  have xb := le_antisymm (hw.2.1.trans (mul_nonpos_of_nonpos_of_nonneg hn hy.diag.2.1)) hx.diag.2.1
  have xc := le_antisymm (hw.2.2.trans (mul_nonpos_of_nonpos_of_nonneg hn hy.diag.2.2)) hx.diag.2.2
  have ex := congrArg Sym.a hr.adj_eq
  have ey := congrArg Sym.b hr.adj_eq
  have ez := congrArg Sym.c hr.adj_eq
  simp only [Sym.adj,Sym.dyad,xa,xb,xc,zero_mul,zero_sub] at ex ey ez
  have vanish (p t : ℝ) (e : -p^2=A.det*t^2) : t=0 := by
    by_contra h
    linarith only [e,sq_nonneg p,mul_pos hr.pd.leading.2.2 (sq_pos_of_ne_zero h)]
  have he := hr.norm
  simp [Sym.form,vanish _ _ ex,vanish _ _ ey,vanish _ _ ez] at he

lemma normalized_difference {r v : V3} {t α : ℝ} (ht : t^2=α)
    (hl : ∀ n, lin r n=α*lin v n) :
    EqualDiff r (scale t v) (r.z^2-(scale t v).z^2) := by
  have h1 := hl (1,0)
  have h2 := hl (0,1)
  simp only [lin] at h1 h2
  constructor <;> simp only [scale,mul_pow,ht] <;> linarith only [h1,h2]

def diffNorm (d r s : V3) (μ : ℝ) :=
  μ+2*crossL d r s+(d.dot r)^2-(d.dot s)^2

lemma form_difference (d : V3) (z : Plane) {r s : V3} {μ : ℝ} (he : EqualDiff r s μ) :
    (pencil d z).form r-(pencil (neg3 d) z).form s=diffNorm d r s μ := by
  have hx := congrArg (fun a : ℝ => z.1*a) he.x
  have hy := congrArg (fun a : ℝ => z.2*a) he.y
  have hz := congrArg (fun a : ℝ => (1-z.1-z.2)*a) he.z
  dsimp only at hx hy hz
  simp only [pencil,neg3,Sym.form,diffNorm,crossL,V3.dot]
  linarith only [hx,hy,hz]

lemma scale_form (m : Sym) (t : ℝ) (v : V3) :
    m.form (scale t v)=t^2*m.form v := by simp only [Sym.form,scale]; ring

lemma scale_act (m : Sym) (t : ℝ) (v : V3) :
    m.act (scale t v)=scale t (m.act v) := by
  simp only [Sym.act,scale]
  congr 1 <;> ring

lemma scaled_norm {B : Table} {z : Plane} {r v : V3} {μ t α : ℝ}
    (hr : Kernel (Plus B z) (fCol B) r) (hv : Kernel (Minus B z) (gCol B) v)
    (ht : t^2=α) (he : EqualDiff r (scale t v) μ) :
    diffNorm (dCol B) r (scale t v) μ=1-α := by
  rw [← form_difference _ z he]
  change (Plus B z).form r-(Minus B z).form (scale t v)=_
  rw [hr.norm,scale_form,hv.norm,ht,mul_one]

#print axioms positive_multiplier
#print axioms scaled_norm
end Star4
