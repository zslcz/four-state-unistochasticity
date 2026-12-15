import Star4.Shape
noncomputable section
namespace Star4
set_option maxHeartbeats 1300000

lemma pair_factor {b c p : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (he : b*c=p^2) :
    ∃ t u : ℝ, t^2=b ∧ u^2=c ∧ t*u=p := by
  rcases hb.eq_or_lt with hz|hp
  · have hm : p^2=0 := by rw [← he,← hz,zero_mul]
    exact ⟨0,Real.sqrt c,by rw [← hz]; norm_num,Real.sq_sqrt hc,
      by rw [zero_mul,sq_eq_zero_iff.mp hm]⟩
  let t := Real.sqrt b
  have ht : t ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  have ha : t^2=b := Real.sq_sqrt hb
  refine ⟨t,p/t,ha,?_,by field_simp [ht]⟩
  rw [div_pow,ha,← he,mul_div_cancel_left₀ _ hp.ne']

private theorem zero_first {m : Sym} (hm : m.PSD) (he : m.a=0) : m.r=0 ∧ m.q=0 := by
  have hv := hm ⟨m.b+1,-m.r,0⟩
  have hw := hm ⟨m.c+1,0,-m.q⟩
  simp only [Sym.form,he] at hv hw
  constructor
  · by_contra hn
    linarith only [hv,mul_pos (add_pos_of_nonneg_of_pos hm.diag.2.1 zero_lt_two)
      (sq_pos_of_ne_zero hn)]
  · by_contra hn
    linarith only [hw,mul_pos (add_pos_of_nonneg_of_pos hm.diag.2.2 zero_lt_two)
      (sq_pos_of_ne_zero hn)]

private theorem pair_gram {m : Sym} (hm : m.PSD) :
    ∃ t u w : ℝ, t^2=m.b ∧ u^2+w^2=m.c ∧ t*u=m.p := by
  have h := hm ⟨0,-m.p,m.b⟩
  simp only [Sym.form] at h
  rcases hm.diag.2.1.eq_or_lt with he|hp
  · have hw := hm ⟨0,m.c+1,-m.p⟩
    simp only [Sym.form,← he] at hw
    have hx : m.p=0 := by
      by_contra hn
      linarith only [hw,mul_pos (add_pos_of_nonneg_of_pos hm.diag.2.2 zero_lt_two)
        (sq_pos_of_ne_zero hn)]
    exact ⟨0,0,Real.sqrt m.c,by simp [← he],by simp [Real.sq_sqrt hm.diag.2.2],by simp [hx]⟩
  let t := Real.sqrt m.b
  have ht : t^2=m.b := Real.sq_sqrt hm.diag.2.1
  let u := m.p/t
  have hu : t*u=m.p := by dsimp only [u]; field_simp [show t ≠ 0 from (Real.sqrt_pos.mpr hp).ne']
  have hs : 0 ≤ m.b*m.c-m.p^2 := by
    apply nonneg_of_mul_nonneg_right _ hp
    linarith only [h]
  have hv : 0 ≤ m.c-u^2 := by
    apply nonneg_of_mul_nonneg_right _ hp
    rw [← hu,mul_pow,ht] at hs
    linarith only [hs]
  exact ⟨t,u,Real.sqrt (m.c-u^2),ht,by rw [Real.sq_sqrt hv]; ring,hu⟩

/-- Explicit planar Gram decomposition including zero pivots. -/
theorem planar {m : Sym} (h : m.PSD) (hz : m.det=0) :
    ∃ p q : V3, gram p q ⟨0,0,0⟩=m := by
  rcases h.diag.1.eq_or_lt with he|ha
  · obtain ⟨hr,hq⟩ := zero_first h he.symm
    obtain ⟨t,u,w,ht,hu,hw⟩ := pair_gram h
    refine ⟨⟨0,t,u⟩,⟨0,0,w⟩,?_⟩
    conv_rhs => rw [show m=Sym.mk m.a m.b m.c m.p m.q m.r from rfl]
    simp [gram,ht,hu,hw,hq,hr,← he]
  let s := Real.sqrt m.a
  let t := m.r/s
  let u := m.q/s
  have hs : s^2=m.a := Real.sq_sqrt ha.le
  have ht : s*t=m.r := by dsimp only [t]; field_simp [show s ≠ 0 from (Real.sqrt_pos.mpr ha).ne']
  have hu : s*u=m.q := by dsimp only [u]; field_simp [show s ≠ 0 from (Real.sqrt_pos.mpr ha).ne']
  have hb : 0 ≤ m.b-t^2 := by
    have hv := h ⟨-m.r,m.a,0⟩
    simp only [Sym.form] at hv
    have hh : m.r^2=m.a*t^2 := by rw [← ht,mul_pow,hs]
    apply nonneg_of_mul_nonneg_right _ (sq_pos_of_pos ha)
    linarith only [hv,congrArg (fun z : ℝ => m.a*z) hh]
  have hc : 0 ≤ m.c-u^2 := by
    have hv := h ⟨-m.q,0,m.a⟩
    simp only [Sym.form] at hv
    have hh : m.q^2=m.a*u^2 := by rw [← hu,mul_pow,hs]
    apply nonneg_of_mul_nonneg_right _ (sq_pos_of_pos ha)
    linarith only [hv,congrArg (fun z : ℝ => m.a*z) hh]
  have hid : (m.b-t^2)*(m.c-u^2)=(m.p-t*u)^2 := by
    apply mul_left_cancel₀ ha.ne'
    unfold Sym.det at hz
    rw [← hs,← ht,← hu] at hz
    rw [← hs]
    linarith only [hz]
  obtain ⟨v,w,hv,hw,hp⟩ := pair_factor hb hc hid
  refine ⟨⟨s,t,u⟩,⟨0,v,w⟩,?_⟩
  conv_rhs => rw [show m=Sym.mk m.a m.b m.c m.p m.q m.r from rfl]
  simp only [gram]
  congr 1 <;> linarith only [hs,ht,hu,hv,hw,hp]

theorem lift_block {m : Sym} {l : V3} (h : (m.block l 1).PSD)
    (hz : (m.block l 1).det=0) : ∃ p q, gram p q l=m := by
  obtain ⟨p,q,he⟩ := planar h hz
  refine ⟨p,q,?_⟩
  have hid : gram p q l = (gram p q ⟨0,0,0⟩).update l 1 := by
    simp [gram,Sym.update]
  rw [hid,he]
  conv_rhs => rw [show m=Sym.mk m.a m.b m.c m.p m.q m.r from rfl]
  simp only [Sym.block,Sym.update]
  congr 1 <;> ring

#print axioms planar
#print axioms lift_block
end Star4
