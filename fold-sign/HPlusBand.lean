import Mathlib.Data.Real.Basic
import Mathlib.Topology.Instances.Real
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace HPlusBand

noncomputable section

private def weighted (g h e a b : ℝ) : ℝ :=
  (30*g+h)*a^2-2*g*b^2-g*(30*g-h)*e

/-- The two affine rescalings are E₁ = 9/20 + 3u/10 and E₃ = (455+24v)/182000.
    The parameter t runs from H− through H₀ to H+. -/
def comparison (u v t : ℝ) : ℝ :=
  let t₀ := (t-1)/50
  let w₁ := 4861/9100+t₀
  let w₂ := 4057/9100-t₀
  let w₃ := 3966/9100-t₀
  let w₄ := 5316/9100+t₀
  let d₁ := w₁+w₂-1
  let d₂ := w₁+w₃-1
  let d₃ := w₁+w₄-1
  let e₁ := 9/20+3*u/10
  let e₃ := (455+24*v)/182000
  let e₂ := w₁^2+w₂^2+w₃^2+w₄^2-e₁-e₃
  let a₁ := -5*e₁-3*(d₁*d₂+d₃)+(d₁*d₃+d₂)
  let a₂ := -5*(d₁*d₂+d₃)-3*e₂+(d₂*d₃+d₁)
  let a₃ := -5*(d₁*d₃+d₂)-3*(d₂*d₃+d₁)+e₃
  let b₁ := 29*e₁+19*(d₁*d₂-d₃)+11*(d₁*d₃-d₂)
  let b₂ := 29*(d₁*d₂-d₃)+19*e₂+11*(d₂*d₃-d₁)
  let b₃ := 29*(d₁*d₃-d₂)+19*(d₂*d₃-d₁)+11*e₃
  let g := -5*a₁-3*a₂+a₃
  let h := 29*b₁+19*b₂+11*b₃
  11*weighted g h e₁ a₁ b₁-10*weighted g h e₂ a₂ b₂+110*weighted g h e₃ a₃ b₃

private def b3 (x a b c d : ℝ) : ℝ :=
  (1-x)^3*a + 3*x*(1-x)^2*b + 3*x^2*(1-x)*c + x^3*d

private def b5 (x a b c d e f : ℝ) : ℝ :=
  (1-x)^5*a + 5*x*(1-x)^4*b + 10*x^2*(1-x)^3*c +
  10*x^3*(1-x)^2*d + 5*x^4*(1-x)*e + x^5*f

/-- Integer Bernstein coefficients of the positive margin, in (u,v,t) order.
    The rational calculation producing them is in hplus_band.py. -/
private def certificate (u v t : ℝ) : ℝ :=
  b3 u
    (b3 v
      (b5 t 73589251659650885506510 94856283815982920893642 115948604158432967768190 136829660747767193263674 157462910285414095990062 177811805423146803280170)
      (b5 t 73838308096223288601210 95158523007257678822262 116305703693735027404250 137243314836954391896694 157934829700396434584762 178343717439405719735670)
      (b5 t 74087421767315848600910 95460817913255337587882 116662857431074934907310 137657021622606588524714 158406800313383124400462 178875679162320543736170)
      (b5 t 74336592661302041505610 95763168522349373190502 117020065358826166277370 138070781093097259147734 158878822112747641437162 179407690580264751281670))
    (b3 v
      (b5 t 57509141613399944077135 79310038681253428426267 100973455245915869588315 122469498293933265748799 143768256032541490875687 164839785199348591965795)
      (b5 t 57767561127051746396835 79625283437777955719887 101347199241995861939375 122903432146784353656819 144264086921431468515387 165399236807116690446295)
      (b5 t 58026044340862885621535 79940590374664563850507 101721003905752882157435 123337425161739619559839 144759975473964977376087 165958744587179876471795)
      (b5 t 58284591243206837751235 80255959480286728818127 102094869225560406242495 123771477327172539457859 145255921678515493457787 166518308527911626042295))
    (b3 v
      (b5 t 32076487326588217179010 52003910136419899365142 71833167631096027002190 91541025722942429327674 111104204125002355667562 130499363660718772682670)
      (b5 t 32341528633253443723710 52329419174128221023762 72220814803887977068250 91992498055391431510694 111621205203733997352262 131083613575930078188170)
      (b5 t 32606640105717187173410 52654996857837803519382 72608529109996135001310 92444036015583791688714 112138270411748350257962 131667926129075651238670)
      (b5 t 32871821732352923528110 52980643175922122852002 72996310537793976801370 92895639591892985861734 112655399737418890384662 132252301308528967834170))
    (b3 v
      (b5 t 29229835841954812135 15675839218108583710267 31265682350599690009815 46782184071420934000299 62208695599422940365687 77528481843883595430795)
      (b5 t 298151651454630581835 16008871252934724733887 31664491416037622790875 47248453599401875458319 62744125583930271095387 78134788782472132961295)
      (b5 t 567150098505003256535 16341978399401306594507 32063374080430943438935 47714795220765354911339 63279626163359493046087 78741164824634118036795)
      (b5 t 836225165366548836235 16675160645881805292127 32462330332153127953995 48181208923884848359359 63815197326084082217787 79347609958743026657295))

private theorem b3_nonneg {x a b c d : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    0 ≤ b3 x a b c d := by
  have : 0 ≤ 1-x := sub_nonneg.mpr hx'
  unfold b3
  positivity

private theorem b5_nonneg {x a b c d e f : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f) :
    0 ≤ b5 x a b c d e f := by
  have : 0 ≤ 1-x := sub_nonneg.mpr hx'
  unfold b5
  positivity

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 12000 in
private theorem certificate_identity (u v t : ℝ) :
    certificate u v t = 34823222382812500000*(-255-comparison u v t) := by
  unfold certificate b3 b5 comparison weighted
  ring

/-- Uniform obstruction to losing the second chord over the full parameter box. -/
theorem comparison_bound {u v t : ℝ} (hu : 0 ≤ u ∧ u ≤ 1)
    (hv : 0 ≤ v ∧ v ≤ 1) (ht : 0 ≤ t ∧ t ≤ 1) : comparison u v t ≤ -255 := by
  have h : 0 ≤ certificate u v t := by
    unfold certificate
    apply b3_nonneg hu.1 hu.2
    all_goals apply b3_nonneg hv.1 hv.2
    all_goals apply b5_nonneg ht.1 ht.2
    all_goals norm_num
  rw [certificate_identity] at h
  linarith only [h]

/-- At the positive first root, a negative selector and cubic coefficient leave the
    second determinant strictly positive after its common zero has been removed. -/
theorem second_positive {L Q C h lam s : ℝ} (hL : 0 < L) (hC : C < 0)
    (hlam : 1 < lam) (hs : 0 < s) (hx : L+Q*s+C*s^2 = 0) (hpsi : 2*h+Q < 0) :
    0 < (lam-1)*(L-h*s) := by
  apply mul_pos (sub_pos.mpr hlam)
  have h₁ := mul_neg_of_neg_of_pos hC (sq_pos_of_pos hs)
  have h₂ := mul_neg_of_neg_of_pos hpsi hs
  nlinarith only [hL, hx, h₁, h₂]

/-- For a concave quadratic with positive constant, a positive argument with
    positive value lies before any positive zero. -/
theorem before_positive_zero {L Q C x y : ℝ} (hL : 0 < L) (hC : C < 0)
    (hx : 0 < x) (hy : 0 < y) (hz : L+Q*y+C*y^2 = 0)
    (hp : 0 < L+Q*x+C*x^2) : x < y := by
  have hid : (y-x)*(L-C*x*y) = y*(L+Q*x+C*x^2) := by
    calc
      _ = y*(L+Q*x+C*x^2)-x*(L+Q*y+C*y^2) := by ring
      _ = _ := by rw [hz]; ring
  have hprod : 0 < (y-x)*(L-C*x*y) := hid.symm ▸ mul_pos hy hp
  have hfac : 0 < L-C*x*y := sub_pos.mpr (lt_trans
    (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hC hx) hy) hL)
  exact sub_pos.mp ((mul_pos_iff_of_pos_right hfac).mp hprod)

/-- A strict chord-length bracket yields an interior interpolation parameter. -/
theorem strict_chord_crossing {d : ℝ → ℝ}
    (hd : ContinuousOn d (Set.Icc (0 : ℝ) 1)) (h₀ : d 0 < 0) (h₁ : 0 < d 1) :
    ∃ s ∈ Set.Ioo (0 : ℝ) 1, d s = 0 := by
  obtain ⟨s, hs, hz⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1) hd
    (show 0 ∈ Set.Icc (d 0) (d 1) from ⟨le_of_lt h₀, le_of_lt h₁⟩)
  have hn₀ : s ≠ 0 := by
    intro he
    subst s
    linarith only [hz,h₀]
  have hn₁ : s ≠ 1 := by
    intro he
    subst s
    linarith only [hz,h₁]
  exact ⟨s, ⟨lt_of_le_of_ne hs.1 (Ne.symm hn₀), lt_of_le_of_ne hs.2 hn₁⟩, hz⟩

/-- Convert a verified chord bracket into a root strictly to the right of the original
    double root. The projection hypothesis records the common singular Gram endpoint. -/
theorem right_residual_root {ξ upper : ℝ} {q rhoX rhoY n₁ : ℝ → ℝ}
    (hd : ContinuousOn (fun t => rhoY t-rhoX t) (Set.Icc (0 : ℝ) 1))
    (h₀ : rhoY 0-rhoX 0 < 0) (h₁ : 0 < rhoY 1-rhoX 1)
    (hρ : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < rhoX t)
    (hn : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < n₁ t)
    (hproj : ∀ t ∈ Set.Ioo (0 : ℝ) 1, rhoY t = rhoX t →
      let x := ξ+rhoX t*n₁ t/4
      x ≤ upper ∧ (x-ξ)^2*q x=0) :
    ∃ x, ξ < x ∧ x ≤ upper ∧ q x = 0 := by
  obtain ⟨t, ht, hz⟩ := strict_chord_crossing hd h₀ h₁
  obtain ⟨hupper, hzero⟩ := hproj t ht (sub_eq_zero.mp hz)
  have hstep := mul_pos (hρ t ht) (hn t ht)
  have hright : ξ < ξ+rhoX t*n₁ t/4 := by linarith only [hstep]
  refine ⟨_, hright, hupper, (mul_eq_zero.mp hzero).resolve_left ?_⟩
  exact pow_ne_zero _ (ne_of_gt (sub_pos.mpr hright))

end
end HPlusBand
