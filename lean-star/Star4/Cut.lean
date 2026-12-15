import Star4.Body
import Star4.GeometryAudit
open Set
noncomputable section
namespace Star4
set_option maxHeartbeats 700000

theorem Body.inter {X Y : Set Plane} (x : Body X) (y : Body Y) : Body (X ∩ Y) :=
  ⟨x.compact.inter_right y.compact.isClosed, x.convex.inter y.convex,
    by rw [interior_inter]; exact ⟨x.center,y.center⟩⟩

lemma Body.outside {K : Set Plane} (h : Body K) {x : Plane} (hx : x ∉ interior K)
    {t : ℝ} (ht : 0 < t) (hm : t • x ∈ K) : t ≤ 1 := by
  by_contra! ht1
  have hi := h.shrink_mem hm (inv_pos.mpr ht).le (inv_lt_one ht1)
  rw [smul_smul,inv_mul_cancel ht.ne',one_smul] at hi
  exact hx hi

def RayQuad (Q : Plane → ℝ) : Prop :=
  ∀ x : Plane, ∃ l h : ℝ, ∀ t : ℝ, Q (t • x)=t*(l+h*t)

/-- The whole complement of the interior, not just a marked ellipse. -/
theorem Body.propagate {K : Set Plane} (b : Body K) {Q : Plane → ℝ}
    (hq : RayQuad Q) (hn : ∀ z ∈ frontier K, Q z < 0) {x : Plane}
    (hx : x ∉ interior K) : Q x < 0 := by
  have h0 : x ≠ 0 := by rintro rfl; exact hx b.center
  obtain ⟨v,hv,hb⟩ := b.hit h0
  obtain ⟨u,hu,ha⟩ := b.hit (neg_ne_zero.mpr h0)
  obtain ⟨l,h,he⟩ := hq x
  have hl : (-u)*(l+h*(-u)) < 0 := by
    rw [← he,neg_smul,← smul_neg]; exact hn _ ha
  have hr : v*(l+h*v) < 0 := (he v) ▸ hn _ hb
  have ht := b.outside hx hv (b.front_mem hb)
  have hh := (GeometryAudit.outside_cut (neg_neg_of_pos hu) hv hl hr ht).2
  rw [← he,one_smul] at hh
  exact hh

/-- The hypotheses are local determinant/PSD facts and the absence of a
    common singular point. No boundary sign or inclusion is assumed. -/
structure Cut (X Y : Set Plane) (P F G : Plane → ℝ) (u : ℝ) : Prop where
  bx : Body X
  byy : Body Y
  pos : 0 < u
  cont : Continuous (fun z => F z-G z)
  quad : RayQuad (fun z => F z-G z)
  xnn : ∀ z ∈ X, 0 ≤ P z-u^2*F z
  ynn : ∀ z ∈ Y, 0 ≤ P z-u^2*G z
  xi : ∀ z ∈ X, z ∈ interior X ↔ 0 < P z-u^2*F z
  yi : ∀ z ∈ Y, z ∈ interior Y ↔ 0 < P z-u^2*G z
  forbidden : ∀ z ∈ X ∩ Y, ¬ (P z-u^2*F z=0 ∧ P z-u^2*G z=0)

namespace Cut
variable {X Y : Set Plane} {P F G : Plane → ℝ} {u : ℝ}
lemma swap (b : Cut X Y P F G u) : Cut Y X P G F u := by
  refine ⟨b.byy,b.bx,b.pos,?_,?_,b.ynn,b.xnn,b.yi,b.xi,?_⟩
  · simpa only [neg_sub] using b.cont.neg
  · intro x
    obtain ⟨l,h,he⟩ := b.quad x
    refine ⟨-l,-h,fun t => ?_⟩
    change G (t • x) - F (t • x) = t*(-l+ -h*t)
    have ht : F (t • x) - G (t • x) = t*(l+h*t) := he t
    linarith only [ht]
  · exact fun z hz hv => b.forbidden z ⟨hz.2,hz.1⟩ ⟨hv.2,hv.1⟩

lemma ne (b : Cut X Y P F G u) {x : Plane} (hx : x ∈ frontier (X ∩ Y)) :
    F x-G x ≠ 0 := by
  have hm := (b.bx.inter b.byy).front_mem hx
  apply GeometryAudit.forbidden_boundary _ (b.forbidden x hm)
  by_contra! hn
  have hi := (b.xi x hm.1).mpr (lt_of_le_of_ne (b.xnn x hm.1) (Ne.symm hn.1))
  have hj := (b.yi x hm.2).mpr (lt_of_le_of_ne (b.ynn x hm.2) (Ne.symm hn.2))
  exact hx.2 (by rw [interior_inter]; exact ⟨hi,hj⟩)

lemma ordered (b : Cut X Y P F G u) {z : Plane} (hz : z ∈ frontier (X ∩ Y))
    (h : F z < G z) :
    (∀ x, x ∉ interior (X ∩ Y) → F x < G x) ∧ Y ⊆ X := by
  have bk := b.bx.inter b.byy
  have hs (x : Plane) (hx : x ∈ frontier (X ∩ Y)) : F x-G x < 0 := by
    have he := GeometryAudit.same_sign bk.connected hz hx b.cont.continuousOn
      (fun _ h' => b.ne h')
    by_contra hn
    exact (not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr h.le) (le_of_not_gt hn))) he
  refine ⟨fun x hx => sub_neg.mp (bk.propagate b.quad hs hx),?_⟩
  intro y hy
  by_contra hout
  have h0 : y ≠ 0 := by rintro rfl; exact hout (interior_subset b.bx.center)
  obtain ⟨t,ht,hf⟩ := bk.hit h0
  have hm := bk.front_mem hf
  have ht1 : t < 1 := by
    have ho : y ∉ interior (X ∩ Y) := fun hi => hout (interior_subset hi).1
    refine lt_of_le_of_ne (bk.outside ho ht hm) ?_
    rintro rfl
    rw [one_smul] at hm
    exact hout hm.1
  have hyi := b.byy.shrink_mem hy ht.le ht1
  have hyp := (b.yi _ hm.2).mp hyi
  have hxpos := mul_pos (sq_pos_of_pos b.pos) (sub_pos.mpr (sub_neg.mp (hs _ hf)))
  have hxi := (b.xi _ hm.1).mpr (by linarith only [hyp,hxpos])
  exact hf.2 (by rw [interior_inter]; exact ⟨hxi,hyi⟩)

theorem dichotomy (b : Cut X Y P F G u) :
    ((∀ x, x ∉ interior (X ∩ Y) → F x < G x) ∧ Y ⊆ X) ∨
    ((∀ x, x ∉ interior (X ∩ Y) → G x < F x) ∧ X ⊆ Y) := by
  have hk := b.bx.inter b.byy
  obtain ⟨t,_,hm⟩ := hk.hit (x:=((1,0) : Plane)) (by simp)
  rcases lt_or_gt_of_ne (sub_ne_zero.mp (b.ne hm)) with hl|hr
  · exact Or.inl (b.ordered hm hl)
  · right
    rw [inter_comm X Y] at hm ⊢
    exact b.swap.ordered hm hr

/-- An outer point fixes the same branch for all inadmissible multipliers. -/
theorem with_anchor (b : Cut X Y P F G u) {Ω : Set Plane} (hk : X ∩ Y ⊆ Ω)
    {z : Plane} (hz : z ∈ frontier Ω) (hs : F z < G z) :
    (∀ x ∈ frontier Ω, F x < G x) ∧ Y ⊆ X := by
  have outs {y : Plane} (hy : y ∈ frontier Ω) : y ∉ interior (X ∩ Y) :=
    fun hi => hy.2 (interior_mono hk hi)
  rcases b.dichotomy with hv|hv
  · exact ⟨fun _ h => hv.1 _ (outs h),hv.2⟩
  exact False.elim ((not_lt.mpr hs.le) (hv.1 _ (outs hz)))

#print axioms dichotomy
#print axioms with_anchor
end Cut
end Star4
