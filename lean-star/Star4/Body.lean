import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.NormedSpace.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
open Set

noncomputable section
namespace Star4
abbrev Plane := ℝ × ℝ

/-- Plane coordinates are translated so that the contact is at zero. -/
structure Body (K : Set Plane) : Prop where
  compact : IsCompact K
  convex : Convex ℝ K
  center : (0 : Plane) ∈ interior K

theorem punctured : IsPreconnected ({0}ᶜ : Set Plane) := by
  let A : Set Plane := Ioi 0 ×ˢ univ
  let B : Set Plane := univ ×ˢ Ioi 0
  let C : Set Plane := Iio 0 ×ˢ univ
  let D : Set Plane := univ ×ˢ Iio 0
  have hA : IsPreconnected A := isPreconnected_Ioi.prod isPreconnected_univ
  have hB : IsPreconnected B := isPreconnected_univ.prod isPreconnected_Ioi
  have hC : IsPreconnected C := isPreconnected_Iio.prod isPreconnected_univ
  have hD : IsPreconnected D := isPreconnected_univ.prod isPreconnected_Iio
  have h : ({0}ᶜ : Set Plane) = A ∪ B ∪ C ∪ D := by
    ext ⟨x,y⟩
    simp only [A,B,C,D,mem_compl_iff,mem_singleton_iff,Prod.mk.injEq,
      mem_union,mem_prod,mem_univ,mem_Ioi,mem_Iio,and_true,true_and]
    change (x,y) ≠ ((0:ℝ),0) ↔ ((0 < x ∨ 0 < y) ∨ x < 0) ∨ y < 0
    rw [ne_eq,Prod.mk.injEq]
    constructor
    · intro hn
      by_contra! he
      exact hn ⟨le_antisymm he.1.1.1 he.1.2, le_antisymm he.1.1.2 he.2⟩
    · rintro (((hx|hy)|hx)|hy) ⟨rfl,rfl⟩ <;> exact lt_irrefl _ (by assumption)
  rw [h]
  have hAB := IsPreconnected.union (1,1) (show (1,1) ∈ A from ⟨(show (0:ℝ)<1 from zero_lt_one),trivial⟩)
    (show (1,1) ∈ B from ⟨trivial,(show (0:ℝ)<1 from zero_lt_one)⟩) hA hB
  have hABC := IsPreconnected.union (-1,1)
    (show (-1,1) ∈ A ∪ B from Or.inr ⟨trivial,(show (0:ℝ)<1 from zero_lt_one)⟩)
    (show (-1,1) ∈ C from ⟨neg_lt_zero.mpr (show (0:ℝ)<1 from zero_lt_one),trivial⟩) hAB hC
  exact IsPreconnected.union (1,-1) (Or.inl (Or.inl ⟨(show (0:ℝ)<1 from zero_lt_one),trivial⟩))
    ⟨trivial,neg_lt_zero.mpr (show (0:ℝ)<1 from zero_lt_one)⟩ hABC hD

namespace Body
variable {K : Set Plane}

lemma nonzero (h : Body K) {x : Plane} (hx : x ∈ frontier K) : x ≠ 0 :=
  fun e => hx.2 (e.symm ▸ h.center)

lemma front_mem (h : Body K) {x : Plane} (hx : x ∈ frontier K) : x ∈ K :=
  h.compact.isClosed.closure_subset hx.1

lemma shrink_mem (h : Body K) {x : Plane} (hx : x ∈ K)
    {t : ℝ} (ht : 0 ≤ t) (hl : t < 1) : t • x ∈ interior K := by
  simpa only [smul_zero,zero_add] using h.convex.combo_interior_self_mem_interior
    h.center hx (sub_pos.mpr hl) ht (sub_add_cancel 1 t)

theorem hit (h : Body K) {x : Plane} (hx : x ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ t • x ∈ frontier K := by
  obtain ⟨M,hM⟩ := h.compact.exists_bound_of_continuousOn (f:=fun z => z)
    continuous_id.continuousOn
  have h0 := hM 0 (interior_subset h.center)
  have hm : 0 ≤ M := (norm_nonneg _).trans h0
  have hn := norm_pos_iff.mpr hx
  let r := (M+1)/‖x‖
  have hr : 0 < r := div_pos (by linarith only [hm]) hn
  have hout : r • x ∉ K := by
    intro hi
    have hle : ‖r • x‖ ≤ M := hM _ hi
    rw [norm_smul,Real.norm_of_nonneg hr.le,show r*‖x‖=M+1 from div_mul_cancel₀ _ hn.ne'] at hle
    linarith only [hle]
  let f := fun s : ℝ => s • x
  have hc : Continuous f := continuous_id.smul continuous_const
  by_contra! hmiss
  have cover : Ici (0:ℝ) ⊆ f ⁻¹' interior K ∪ f ⁻¹' Kᶜ := by
    intro s hs
    by_cases hi : f s ∈ K
    · left
      change f s ∈ interior K
      rcases (show 0 ≤ s from hs).eq_or_lt with he|he
      · simpa [f,← he] using h.center
      · by_contra hu
        exact hmiss s he ⟨subset_closure hi,hu⟩
    exact Or.inr hi
  obtain ⟨s,_,hl,hr'⟩ := isPreconnected_Ici _ _ (isOpen_interior.preimage hc)
    (h.compact.isClosed.isOpen_compl.preimage hc) cover
    ⟨0,show (0:ℝ) ≤ 0 from le_rfl,show f 0 ∈ interior K by simpa [f] using h.center⟩ ⟨r,hr.le,hout⟩
  exact hr' (interior_subset hl)

def unit (x : Plane) : Plane := ‖x‖⁻¹ • x
lemma unit_cont : ContinuousOn unit ({0}ᶜ : Set Plane) :=
  (continuous_norm.continuousOn.inv₀ (fun _ hx => norm_ne_zero_iff.mpr hx)).smul
    continuous_id.continuousOn
lemma unit_scale {t : ℝ} (ht : 0 < t) (x : Plane) : unit (t • x) = unit x := by
  unfold unit
  rw [norm_smul,Real.norm_of_nonneg ht.le,smul_smul,mul_inv_rev,mul_assoc,inv_mul_cancel ht.ne',mul_one]

lemma compare (h : Body K) {x y : Plane} (hx : x ∈ frontier K)
    (hy : y ∈ frontier K) (he : unit x=unit y) : ‖y‖ ≤ ‖x‖ := by
  have hx0 := norm_pos_iff.mpr (h.nonzero hx)
  have hy0 := norm_pos_iff.mpr (h.nonzero hy)
  by_contra hn
  have hi := h.shrink_mem (h.front_mem hy) (div_pos hx0 hy0).le
    ((div_lt_one hy0).mpr (lt_of_not_ge hn))
  have eq : (‖x‖ / ‖y‖) • y = x := by
    rw [div_eq_mul_inv,← smul_smul,← show ‖x‖⁻¹ • x = ‖y‖⁻¹ • y from he,
        smul_smul,mul_inv_cancel hx0.ne',one_smul]
  exact hx.2 (eq ▸ hi)

lemma unit_inj (h : Body K) : InjOn unit (frontier K) := by
  intro x hx y hy he
  have en := le_antisymm (h.compare hy hx he.symm) (h.compare hx hy he)
  have hn := (norm_ne_zero_iff.mpr (h.nonzero hx))
  unfold unit at he
  rw [← en] at he
  simpa only [smul_smul,mul_inv_cancel hn,one_smul] using
    congrArg (fun z : Plane => ‖x‖ • z) he

theorem connected (h : Body K) : IsPreconnected (frontier K) := by
  have hn : frontier K ⊆ ({0}ᶜ : Set Plane) := fun _ hx => h.nonzero hx
  have hE : unit '' frontier K = unit '' ({0}ᶜ : Set Plane) := by
    refine Subset.antisymm (image_mono hn) ?_
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨t,ht,hm⟩ := h.hit hx
    exact ⟨_,hm,unit_scale ht x⟩
  have hc : IsPreconnected (unit '' frontier K) := by
    rw [hE]; exact punctured.image unit unit_cont
  have hf : IsCompact (frontier K) :=
    h.compact.of_isClosed_subset isClosed_frontier (fun _ hx => h.front_mem hx)
  have hc' (A : Set Plane) (ha : IsClosed A) : IsClosed (unit '' (frontier K ∩ A)) :=
    ((hf.inter_right ha).image_of_continuousOn
      (unit_cont.mono (fun _ hx => hn hx.1))).isClosed
  rw [isPreconnected_iff_subset_of_disjoint_closed] at hc ⊢
  intro A B ha hb cover hd
  have cv : unit '' frontier K ⊆ unit '' (frontier K ∩ A) ∪ unit '' (frontier K ∩ B) := by
    rintro _ ⟨x,hx,rfl⟩
    rcases cover hx with hv|hv
    · exact Or.inl ⟨x,⟨hx,hv⟩,rfl⟩
    · exact Or.inr ⟨x,⟨hx,hv⟩,rfl⟩
  have dis : unit '' frontier K ∩ (unit '' (frontier K ∩ A) ∩ unit '' (frontier K ∩ B)) = ∅ := by
    apply eq_empty_of_forall_not_mem
    rintro _ ⟨_,⟨x,⟨hx,xa⟩,rfl⟩,⟨y,⟨hy,yb⟩,he⟩⟩
    have he' := h.unit_inj hy hx he
    exact (show x ∉ frontier K ∩ (A ∩ B) by rw [hd]; simp) ⟨hx,xa,he' ▸ yb⟩
  have lift (T : Set Plane) (ht : unit '' frontier K ⊆ unit '' (frontier K ∩ T)) :
      frontier K ⊆ T := by
    intro x hx
    obtain ⟨y,⟨hy,ht'⟩,he⟩ := ht ⟨x,hx,rfl⟩
    exact (h.unit_inj hy hx he) ▸ ht'
  exact (hc _ _ (hc' A ha) (hc' B hb) cv dis).imp (lift _) (lift _)

#print axioms connected
end Body
end Star4
