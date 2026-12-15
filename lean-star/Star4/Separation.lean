import Star4.Pencil
open Set
noncomputable section
namespace Star4.Sym
set_option maxHeartbeats 1200000

variable {A B : Sym} {f g : V3} {z : Plane} {a : ℝ}

def Excluded (A B : Sym) (f g : V3) (a : ℝ) :=
  ∀ u ∈ Ioo a 1, ∀ x, ¬ joint A B f g u x

/-- Oriented conclusions (7) and (19) with the same choice of side. -/
structure Ordered (A B : Sym) (f g : V3) (a : ℝ) : Prop where
  left : A.PD
  right : B.PD
  same : A.region=B.region
  strict : ∀ x ∈ frontier A.region, 0 ≤ A.coeff f x ∧ A.coeff f x < B.coeff g x
  nest : ∀ u ∈ Ioo a 1, (B.block g u).region ⊆ (A.block f u).region
  last : (B.block g 1).region ⊆ (A.block f 1).region

lemma limit_block (ha : a < 1)
    (hh : ∀ u ∈ Ioo a 1, z ∈ (A.block f u).region) :
    z ∈ (A.block f 1).region := by
  change ((A.block f 1).shift z).PSD
  rw [commute]
  intro v
  rw [block_form]
  let S := {t : ℝ | 0 ≤ (A.shift z).form v-t^2*(f.dot v)^2}
  have hs : IsClosed S := by
    apply isClosed_le continuous_const
    poly_cont
  have he : Ioo a 1 ⊆ S := by
    intro u hu
    have hi : ((A.block f u).shift z).PSD := hh u hu
    rw [commute] at hi
    have h := hi v
    rw [block_form] at h
    exact h
  have hcl := closure_minimal he hs
  rw [closure_Ioo ha.ne] at hcl
  exact hcl ⟨ha.le,le_rfl⟩

lemma at_frontier (h : A.PD) (hz : z ∈ frontier A.region) (f : V3) :
    0 ≤ A.coeff f z := by
  have hm := (body h).front_mem hz
  have hd : (A.shift z).det = 0 := le_antisymm
    (le_of_not_gt fun hv => hz.2 ((interior_iff h hm).mpr hv)) (PSD.det_nn hm)
  exact adj_zero_det hm hd f

lemma orient (hs : common A B) (h : joint A B f g 1 0)
    (ha : a ∈ Ico (0:ℝ) 1) (bad : Excluded A B f g a)
    (hz : z ∈ frontier A.region) (he : A.coeff f z < B.coeff g z) :
    Ordered A B f g a := by
  have hp {u : ℝ} (hu : u ∈ Ioo a 1) : u ∈ Ioo (0:ℝ) 1 :=
    ⟨lt_of_le_of_lt ha.1 hu.1,hu.2⟩
  have key (u : ℝ) (hu : u ∈ Ioo a 1) :
      (∀ x ∈ frontier A.region, A.coeff f x < B.coeff g x) ∧
      (B.block g u).region ⊆ (A.block f u).region :=
    (make_cut hs h (hp hu) (bad u hu)).with_anchor (Ω:=A.region)
      (fun _ hm => region_sub A f u hm.1) hz he
  obtain ⟨u,hu⟩ := exists_between ha.2
  obtain ⟨pa,pb⟩ := regular hs h (hp hu) (bad u hu)
  refine ⟨pa,pb,equal_region pa pb hs,fun x hx => ⟨at_frontier pa hx f,
    (key u hu).1 x hx⟩,fun v hv => (key v hv).2,?_⟩
  intro x hx
  exact limit_block ha.2 fun v hv => (key v hv).2 (region_mono hx (hp hv))

lemma joint.swap (h : joint A B f g a z) : joint B A g f a z :=
  ⟨⟨h.1.2,h.1.1⟩,h.2.2,h.2.1⟩

/-- A complete implication between the actual symmetric-matrix predicates:
    a common singular realization at u=1 and no such realization for
    a<u<1 force both the boundary sign and the inclusion at u=1. -/
theorem separation (hs : common A B) (h : joint A B f g 1 0)
    (ha : a ∈ Ico (0:ℝ) 1) (bad : Excluded A B f g a) :
    Ordered A B f g a ∨ Ordered B A g f a := by
  obtain ⟨u,hu⟩ := exists_between ha.2
  have hp : u ∈ Ioo (0:ℝ) 1 := ⟨lt_of_le_of_lt ha.1 hu.1,hu.2⟩
  obtain ⟨pa,pb⟩ := regular hs h hp (bad u hu)
  obtain ⟨t,_,hz⟩ := (body pa).hit (x:=((1,0) : Plane)) (by simp)
  have ho : t • ((1,0) : Plane) ∉ interior ((A.block f u).region ∩ (B.block g u).region) :=
    fun hi => hz.2 (interior_mono
      (show (A.block f u).region ∩ (B.block g u).region ⊆ A.region
        from fun _ ht => region_sub A f u ht.1) hi)
  rcases (make_cut hs h hp (bad u hu)).dichotomy with hn|hn
  · exact Or.inl (orient hs h ha bad hz (hn.1 _ ho))
  · have hz' := hz
    rw [equal_region pa pb hs] at hz'
    exact Or.inr (orient (fun x => (hs x).symm) h.swap ha
      (fun v hv x he => bad v hv x he.swap) hz' (hn.1 _ ho))

#print axioms separation
end Star4.Sym
