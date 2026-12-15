import Star4.Basic
open ComplexConjugate Set
noncomputable section
namespace Star4

private def rot (U : Amp) (a b : I) (p q : ℝ) : Amp := fun i j =>
  if i=a then p*U a j+q*U b j
  else if i=b then p*U b j-q*U a j else U i j

private theorem rotate_ortho {U : Amp} (hu : Ortho U) {a b : I} (h : a ≠ b)
    {p q : ℝ} (hp : p^2+q^2=1) : Ortho (rot U a b p q) := by
  intro j k
  let f := fun i => U i j * conj (U i k)
  let g := fun i => rot U a b p q i j * conj (rot U a b p q i k)
  have he : g a + g b = f a + f b := by
    have hh : (p:ℂ)^2+(q:ℂ)^2=1 := by exact_mod_cast hp
    simp only [f,g,rot,if_true,if_neg h.symm,map_add,map_mul,map_sub,Complex.conj_ofReal]
    calc
      _ = ((p:ℂ)^2+(q:ℂ)^2)*(U a j * conj (U a k)+U b j * conj (U b k)) := by ring
      _ = _ := by rw [hh,one_mul]
  have sum (w : I → ℂ) :
      ∑ i, w i = (∑ i ∈ (Finset.univ.erase a).erase b, w i) + (w a+w b) := by
    rw [Finset.sum_erase_eq_sub (Finset.mem_erase.mpr ⟨h.symm,Finset.mem_univ b⟩),
        Finset.sum_erase_eq_sub (Finset.mem_univ a)]
    ring
  change ∑ i, g i = _
  rw [← hu j k]
  change ∑ i, g i = ∑ i, f i
  rw [sum g,sum f,he]
  apply congrArg (· + (f a+f b))
  apply Finset.sum_congr rfl
  intro i hi
  obtain ⟨hb,ha,_⟩ := (show i ≠ b ∧ i ≠ a ∧ True by simpa using hi)
  simp [f,g,rot,ha,hb]

private def co (t : ℝ) := (1-t^2)/(1+t^2)
private def si (t : ℝ) := (2*t)/(1+t^2)
private lemma den (t : ℝ) : 1+t^2 ≠ 0 := by linarith [sq_nonneg t]
private lemma unit (t : ℝ) : co t ^ 2 + si t ^ 2 = 1 := by
  unfold co si
  field_simp [den t]
  ring

/-- A missing entry can be opened in any prescribed open neighborhood. -/
theorem open_entry {U : Amp} (hu : Ortho U) {S : Set Amp} (hs : IsOpen S)
    (hw : U ∈ S) (a j : I) : ∃ V ∈ S, Ortho V ∧ V a j ≠ 0 := by
  by_cases h : U a j ≠ 0
  · exact ⟨U,hw,hu,h⟩
  have he := not_ne_iff.mp h
  have hne : ∃ b, U b j ≠ 0 := by
    by_contra! hn
    have hv := hu j j
    simp [hn] at hv
  obtain ⟨b,hb⟩ := hne
  have hab : a ≠ b := by rintro rfl; exact hb he
  let path := fun t : ℝ => rot U a b (co t) (si t)
  have cp : Continuous co :=
    (continuous_const.sub (continuous_id.pow 2)).div
      (continuous_const.add (continuous_id.pow 2)) den
  have cq : Continuous si :=
    (continuous_const.mul continuous_id).div (continuous_const.add (continuous_id.pow 2)) den
  have cp' : Continuous (fun t => (co t : ℂ)) := Complex.continuous_ofReal.comp cp
  have cq' : Continuous (fun t => (si t : ℂ)) := Complex.continuous_ofReal.comp cq
  have hc : Continuous path := by
    apply continuous_pi; intro i; apply continuous_pi; intro k
    dsimp only [path,rot]
    by_cases ha : i=a
    · simp only [if_pos ha]
      exact (cp'.mul continuous_const).add (cq'.mul continuous_const)
    simp only [if_neg ha]
    by_cases hbi : i=b
    · simp only [if_pos hbi]
      exact (cp'.mul continuous_const).sub (cq'.mul continuous_const)
    simp only [if_neg hbi]
    exact continuous_const
  have hz : path 0=U := by
    funext i k
    by_cases ha : i=a
    · simp [path,rot,co,si,ha]
    by_cases hbi : i=b
    · simp [path,rot,co,si,hbi,hab.symm]
    simp [path,rot,ha,hbi]
  have hm : (0:ℝ) ∈ path ⁻¹' S := show path 0 ∈ S by rw [hz]; exact hw
  obtain ⟨l,r,hlr,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp ((hs.preimage hc).mem_nhds hm)
  obtain ⟨t,ht,htr⟩ := exists_between hlr.2
  refine ⟨path t,hsub ⟨lt_trans hlr.1 ht,htr⟩,rotate_ortho hu hab (unit t),?_⟩
  have hs0 : si t ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero ht.ne') (den t)
  simp [path,rot,he,hs0,hb]

theorem fill_entries (F : Finset (I × I)) {S : Set Amp} (hs : IsOpen S)
    (hw : ∃ U ∈ S, Ortho U) :
    ∃ V ∈ S, Ortho V ∧ ∀ p ∈ F, V p.1 p.2 ≠ 0 := by
  classical
  induction F using Finset.induction_on generalizing S with
  | empty =>
    obtain ⟨U,hU,h⟩ := hw
    exact ⟨U,hU,h,by simp⟩
  | @insert p F _ ih =>
    obtain ⟨U,hU,h⟩ := hw
    obtain ⟨V,hV,hv,he⟩ := open_entry h hs hU p.1 p.2
    have ho : IsOpen (S ∩ {W : Amp | W p.1 p.2 ≠ 0}) :=
      hs.inter (isOpen_ne.preimage (entryCont p.1 p.2))
    obtain ⟨W,hW,ho',hF⟩ := ih ho ⟨V,⟨hV,he⟩,hv⟩
    refine ⟨W,hW.1,ho',?_⟩
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl|hq
    · exact hW.2
    · exact hF q hq

theorem positive_gap (hn : ¬ Star) :
    ∃ B ∈ feasible, Positive B ∧ ∃ a ∈ Icc (0:ℝ) 1, ray B a ∉ feasible := by
  unfold Star at hn
  push_neg at hn
  obtain ⟨_,⟨U,hU,rfl⟩,a,ha,hbad⟩ := hn
  let S := (fun V => ray (born V) a) ⁻¹' feasibleᶜ
  have ho : IsOpen S := compact_feasible.isClosed.isOpen_compl.preimage
    ((continuous_ray a).comp continuous_born)
  obtain ⟨V,hV,hv,hpos⟩ := fill_entries Finset.univ ho ⟨U,hbad,hU⟩
  exact ⟨born V,⟨V,hv,rfl⟩,fun i j => Complex.normSq_pos.mpr
    (hpos (i,j) (Finset.mem_univ _)),a,ha,hV⟩

#print axioms positive_gap
end Star4
