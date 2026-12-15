import Star4.Kernel
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Add
open Set Filter Topology

noncomputable section
namespace Star4
set_option maxHeartbeats 2200000
variable {m : Sym} {f r : V3}

theorem quotient_zero {F G : ℝ → ℝ} {a : ℝ} (hf : HasDerivAt F a 0)
    (hg : ContinuousAt G 0) (hz : F 0=0) (hn : G 0≠0) :
    HasDerivAt (fun t => F t/G t) (a/G 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope] at hf ⊢
  have h := hf.div (hg.mono_left nhdsWithin_le_nhds) hn
  refine h.congr' (Filter.eventually_of_forall fun t => ?_)
  simp only [Pi.div_apply,slope_def_field,hz,zero_div,sub_zero,div_eq_mul_inv]
  ring

namespace Sym
structure Jet (M : ℝ → Sym) (D : Sym) : Prop where
  a : HasDerivAt (fun t => (M t).a) D.a 0
  b : HasDerivAt (fun t => (M t).b) D.b 0
  c : HasDerivAt (fun t => (M t).c) D.c 0
  p : HasDerivAt (fun t => (M t).p) D.p 0
  q : HasDerivAt (fun t => (M t).q) D.q 0
  r : HasDerivAt (fun t => (M t).r) D.r 0

variable {M : ℝ → Sym} {D : Sym}
def tracePair (H W : Sym) :=
  H.a*W.a+H.b*W.b+H.c*W.c+2*(H.p*W.p+H.q*W.q+H.r*W.r)

theorem Jet.detD (h : Jet M D) :
    HasDerivAt (fun t => (M t).det) (tracePair (M 0).adj D) 0 := by
  have e := (((((h.a.mul h.b).mul h.c).add
    (((h.p.const_mul 2).mul h.q).mul h.r)).sub (h.a.mul (h.p.pow 2))).sub
    (h.b.mul (h.q.pow 2))).sub (h.c.mul (h.r.pow 2))
  convert e using 1
  simp only [tracePair,adj]
  norm_num
  ring

theorem Jet.shift (h : Jet M D) (v : V3) : Jet (fun t => (M t).sub v) D :=
  ⟨h.a.add_const _,h.b.add_const _,h.c.add_const _,h.p.add_const _,h.q.add_const _,h.r.add_const _⟩

theorem Jet.eventually_pd (h : Jet M D) (hp : (M 0).PD) : ∀ᶠ t in 𝓝 (0:ℝ), (M t).PD := by
  have hc := ((h.a.mul h.b).sub (h.r.pow 2)).continuousAt
  have h1 := continuousAt_const.eventually_lt h.a.continuousAt hp.leading.1
  have h2 := continuousAt_const.eventually_lt hc hp.leading.2.1
  have h3 := continuousAt_const.eventually_lt h.detD.continuousAt hp.leading.2.2
  filter_upwards [h1,h2,h3] with t ht1 ht2 ht3
  exact sylvester ht1 ht2 ht3

theorem Jet.scaled (h : Jet M D) (hm : Kernel (M 0) f r) :
    ∃ u : ℝ → ℝ, u 0=1 ∧ HasDerivAt u (D.form r/2) 0 ∧
      ∀ᶠ t in 𝓝 (0:ℝ), ((M t).sub (scale (u t) f)).PSD ∧
                         ((M t).sub (scale (u t) f)).det=0 := by
  let F := fun t => ((M t).sub f).det
  let P := fun t => (M t).det
  let G := fun t => P t-F t
  have h0 : F 0=0 := by
    dsimp only [F,sub]
    rw [det_block,← hm.act,identity,hm.norm]; ring
  have hpos : 0 < P 0 := hm.pd.leading.2.2
  have hg0 : G 0=P 0 := by simp [G,h0]
  have hgpos : 0 < G 0 := hg0.symm ▸ hpos
  have hd : HasDerivAt F (P 0 * D.form r) 0 := by
    have ht := (h.shift f).detD
    have hh : tracePair ((M 0).sub f).adj D=P 0*D.form r := by
      rw [hm.adj_eq]
      simp only [dyad,tracePair,P,form]; ring
    rw [← hh]
    exact ht
  have cg : ContinuousAt G 0 := h.detD.continuousAt.sub hd.continuousAt
  let w := fun t => 1 + F t/G t
  have hw : w 0=1 := by simp [w,h0]
  have dw : HasDerivAt w (D.form r) 0 := by
    have he := (quotient_zero hd cg h0 hgpos.ne').const_add 1
    rw [hg0,mul_div_cancel_left₀ _ hpos.ne'] at he
    exact he
  refine ⟨fun t => Real.sqrt (w t),by simp [hw],?_,?_⟩
  · have hh := dw.sqrt (show w 0≠0 by rw [hw]; exact one_ne_zero)
    rw [hw,Real.sqrt_one,mul_one] at hh
    exact hh
  have hwp : 0 < w 0 := hw.symm ▸ zero_lt_one
  filter_upwards [h.eventually_pd hm.pd, cg.eventually_ne hgpos.ne',
    continuousAt_const.eventually_lt dw.continuousAt hwp] with t ht hne hw'
  have hgt : (M t).adj.form f=G t := by
    dsimp only [G,P,F,sub]
    rw [det_block]; ring
  have hdt : ((M t).sub (scale (Real.sqrt (w t)) f)).det=0 := by
    rw [sub,scale_block,det_block,hgt,Real.sq_sqrt hw'.le]
    change P t-(1+F t/G t)*G t=0
    rw [add_mul,div_mul_cancel₀ _ hne]
    dsimp only [G]; ring
  exact ⟨recover_psd ht hdt,hdt⟩

#print axioms Jet.scaled
end Sym
end Star4
