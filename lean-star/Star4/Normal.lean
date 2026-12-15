import Star4.Frobenius
import Star4.Density

open Set
noncomputable section
namespace Star4
set_option maxHeartbeats 1100000

private lemma safe_cost {A : Table} (hm : A ∈ feasible) (hp : Positive A)
    {a : ℝ} (hbad : ray A a ∉ feasible) :
    ∃ c : ℝ, 0 < c ∧ (∀ B ∈ feasible, c < sq (ray A a - B)) ∧
      ∀ t ∈ Icc (0:ℝ) 1, ∀ B : Table, sq (ray A t - B) ≤ c → Positive B := by
  obtain ⟨C,hC,hmin⟩ := compact_feasible.exists_isMinOn ⟨A,hm⟩
    (continuous_sq.comp (continuous_const.sub continuous_id :
      Continuous (fun B : Table => ray A a - B))).continuousOn
  have hs := sq_pos_sub (show ray A a ≠ C by intro e; exact hbad (e.symm ▸ hC))
  obtain ⟨p,_,hpmin⟩ := Finset.univ.exists_min_image (fun p : I × I => A p.1 p.2)
    Finset.univ_nonempty
  let d := min (1/4 : ℝ) (A p.1 p.2)
  have hd : 0 < d := lt_min (by norm_num) (hp _ _)
  obtain ⟨c,hc,hlt⟩ := exists_between (lt_min hs (sq_pos_of_pos hd))
  refine ⟨c,hc,fun B hb => lt_of_lt_of_le (lt_min_iff.mp hlt).1 (hmin hb),?_⟩
  intro t ht B hcost i j
  have hdj : d ≤ A i j := le_trans (min_le_right _ _) (hpmin (i,j) (Finset.mem_univ _))
  have hdi : d ≤ 1/4 := min_le_left _ _
  have hlow : d ≤ ray A t i j := by
    rw [ray_entry]
    linarith only [mul_le_mul_of_nonneg_left hdj ht.1,
      mul_le_mul_of_nonneg_left hdi (sub_nonneg.mpr ht.2)]
  by_contra hn
  have hh : d ≤ (ray A t - B) i j := by
    change d ≤ ray A t i j - B i j
    linarith only [hlow,le_of_not_gt hn]
  have hx := (pow_le_pow_left hd.le hh 2).trans ((entry_le _ i j).trans hcost)
  exact (not_lt.mpr hx) (lt_min_iff.mp hlt).2

/-- A one-sided comparison suffices even when t is the right endpoint. -/
private lemma tilt {A B : Table} {a t c : ℝ} (hat : a < t) (hc : 0 < c)
    (hmin : ∀ s ∈ Icc a t, sq (ray A t-B)+c*t ≤ sq (ray A s-B)+c*s) :
    frob (ray A t-B) (A-J) < 0 := by
  let D := A-J
  let R := ray A t-B
  have hv : 0 < sq D+1 := add_pos_of_nonneg_of_pos (sq_nonneg' D) zero_lt_one
  obtain ⟨s,hs,hu⟩ := exists_between (lt_min (sub_pos.mpr hat) (div_pos hc hv))
  have ht := (lt_min_iff.mp hu).1
  have hsmall := (lt_div_iff hv).mp (lt_min_iff.mp hu).2
  have h := hmin (t-s) ⟨by linarith only [ht],sub_le_self _ hs.le⟩
  have hmove : ray A (t-s)-B=R-s • D := by
    funext i j
    simp only [R,D,ray,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [hmove,sq_move] at h
  change sq R + c*t ≤ _ at h
  change frob R D < 0
  by_contra hn
  linarith only [h, mul_lt_mul_of_pos_left hsmall hs, sq_nonneg s,
    mul_nonneg hs.le (le_of_not_gt hn)]

/-- Minimize over the whole compact set, without parametrizing any realization.
    This is a theorem about actual complex unitaries, with no regularity premise. -/
theorem gap_contact (hn : ¬ Star) : ∃ B R : Table, Contact B R := by
  obtain ⟨A,hA,hpos,a,ha,hbad⟩ := positive_gap hn
  obtain ⟨c,hc,hcost,hsafe⟩ := safe_cost hA hpos hbad
  let f : ℝ × Table → ℝ := fun p => sq (ray A p.1 - p.2)+c*p.1
  have hr : Continuous (fun t => ray A t) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hf : Continuous f := (continuous_sq.comp ((hr.comp continuous_fst).sub continuous_snd)).add
    (continuous_const.mul continuous_fst)
  obtain ⟨⟨t,B⟩,⟨ht,hB⟩,hmin⟩ := (isCompact_Icc.prod compact_feasible).exists_isMinOn
    (show (Icc a 1 ×ˢ feasible).Nonempty from ⟨(1,A),⟨ha.2,le_rfl⟩,hA⟩) hf.continuousOn
  change t ∈ Icc a 1 at ht
  have best (s : ℝ) (X : Table) (hs : s ∈ Icc a 1) (hx : X ∈ feasible) :
      sq (ray A t-B)+c*t ≤ sq (ray A s-X)+c*s := by
    have hh := hmin (show (s,X) ∈ Icc a 1 ×ˢ feasible from ⟨hs,hx⟩)
    exact hh
  have hbound : sq (ray A t-B)+c*t ≤ c := by
    have h : sq (ray A t-B)+c*t ≤ sq (ray A 1-A)+c*1 :=
      best 1 A ⟨ha.2,le_rfl⟩ hA
    simpa [ray_one,sq,frob] using h
  have ht0 := le_trans ha.1 ht.1
  have hsmall : sq (ray A t-B) ≤ c := by linarith only [hbound,mul_nonneg hc.le ht0]
  have hat : a < t := lt_of_le_of_ne ht.1 (fun he => (not_lt.mpr hsmall)
    (show c < sq (ray A t-B) from he ▸ hcost B hB))
  have hneg := tilt (A:=A) (B:=B) hat hc fun s hs =>
    best s B ⟨hs.1,hs.2.trans ht.2⟩ hB
  let R := ray A t-B
  refine ⟨B,R,hB,hsafe t ⟨ht0,ht.2⟩ B hsmall,?_,?_⟩
  · have he : J-B=R-t • (A-J) := by
      funext i j
      simp only [R,ray,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      ring
    rw [he,frob_sub,frob_scale]
    exact sub_pos.mpr (lt_of_lt_of_le
      (mul_neg_of_pos_of_neg (lt_of_le_of_lt ha.1 hat) hneg) (sq_nonneg' R))
  · intro C hC
    have he : R-(C-B)=ray A t-C := by
      funext i j
      simp only [R,Pi.sub_apply]
      ring
    rw [he]
    exact le_of_add_le_add_right (show sq R+c*t ≤ sq (ray A t-C)+c*t from
      best t C ht hC)

theorem contact_gap {B R : Table} (h : Contact B R) : ¬ Star := by
  intro hs
  obtain ⟨δ,hd,hex⟩ := h.excludes h.toward
  obtain ⟨s,hs0,hu⟩ := exists_between (lt_min hd zero_lt_one)
  have hl := lt_min_iff.mp hu
  apply hex s ⟨hs0,hl.1⟩
  have he : B+s • (J-B)=ray B (1-s) := by
    funext i j
    simp only [ray,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [he]
  exact hs _ h.member _ ⟨sub_nonneg.mpr hl.2.le,sub_le_self _ hs0.le⟩

theorem failure_iff_contact : (¬ UnitaryTarget) ↔ ∃ B R, Contact B R := by
  rw [target_iff]
  exact ⟨gap_contact,by rintro ⟨_,_,h⟩; exact contact_gap h⟩

#print axioms failure_iff_contact
end Star4
