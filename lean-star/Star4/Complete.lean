import Star4.Basic
noncomputable section
open ComplexConjugate
namespace Star4
set_option maxHeartbeats 1100000
abbrev Col := I → ℂ
def ip (a b : Col) := ∑ i, a i * conj (b i)
def energy (a : Col) := ∑ i, Complex.normSq (a i)
theorem ip_self (a : Col) : ip a a=(energy a:ℂ) := by
  simp only [ip,energy,Fin.sum_univ_four,Complex.mul_conj,Complex.ofReal_add]
lemma flip_zero {a b : Col} (h : ip a b=0) : ip b a=0 := by
  have he : ip b a=conj (ip a b) := by
    simp only [ip,Fin.sum_univ_four,map_add,map_mul,starRingEnd_self_apply]
    ring
  rw [he,h,map_zero]
lemma energy_one {a : Col} (h : ip a a=1) : energy a=1 := by
  rw [ip_self] at h
  exact_mod_cast h

def residual (a b c : Col) (i : I) : Col :=
  fun k => (if k=i then (1:ℂ) else 0)-conj (a i)*a k-conj (b i)*b k-conj (c i)*c k

theorem residual_ip (a b c x : Col) (i : I) :
    ip (residual a b c i) x =
      conj (x i)-conj (a i)*ip a x-conj (b i)*ip b x-conj (c i)*ip c x := by
  unfold ip residual
  simp only [sub_mul,Finset.sum_sub_distrib,Finset.mul_sum,mul_assoc]
  simp [ite_mul]

lemma reserve {a b c : Col} (ha : ip a a=1) (hb : ip b b=1)
    (hc : c=0 ∨ ip c c=1) : ∃ i, residual a b c i i ≠ 0 := by
  by_contra! he
  have h (i : I) : Complex.normSq (a i)+Complex.normSq (b i)+Complex.normSq (c i)=1 := by
    have hh := he i
    simp only [residual,if_true,mul_comm (conj _),Complex.mul_conj] at hh
    have ht := congrArg Complex.re hh
    simp only [Complex.sub_re,Complex.ofReal_re,Complex.one_re,Complex.zero_re] at ht
    linarith only [ht]
  have hv : energy a+energy b+energy c=4 := by
    unfold energy
    rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    simp only [h,Fin.sum_univ_four]
    norm_num
  rw [energy_one ha,energy_one hb] at hv
  rcases hc with rfl|hc
  · have hz : energy (0:Col)=0 := by simp [energy]
    linarith only [hz,hv]
  · linarith only [energy_one hc,hv]

lemma normalize {v : Col} {i : I} (hv : v i ≠ 0) :
    ∃ w : Col, ip w w=1 ∧ ∀ x : Col, ip v x=0 → ip w x=0 := by
  have he : 0 < energy v := Finset.sum_pos'
    (fun _ _ => Complex.normSq_nonneg _) ⟨i,Finset.mem_univ _,Complex.normSq_pos.mpr hv⟩
  let t := Real.sqrt (energy v)
  have ht : t ≠ 0 := (Real.sqrt_pos.mpr he).ne'
  let w := fun k => (t⁻¹:ℝ)*v k
  refine ⟨w,?_,?_⟩
  · have hh : energy w=1 := by
      have ee : energy w=t⁻¹*t⁻¹*energy v := by
        simp only [energy,w,Complex.normSq_mul,Complex.normSq_ofReal,Finset.mul_sum]
      rw [ee,← show t^2=energy v from Real.sq_sqrt he.le]
      field_simp [ht]
      ring
    rw [ip_self,hh,Complex.ofReal_one]
  intro x hx
  have hh : ip w x=((t⁻¹ : ℝ):ℂ)*ip v x := by
    simp only [ip,w,Finset.mul_sum,mul_assoc]
  rw [hh,hx,mul_zero]

theorem extend {a b c : Col} (ha : ip a a=1) (hb : ip b b=1)
    (hc : c=0 ∨ ip c c=1) (hab : ip a b=0) (hac : ip a c=0) (hbc : ip b c=0) :
    ∃ d : Col, ip d d=1 ∧ ip a d=0 ∧ ip b d=0 ∧ ip c d=0 := by
  obtain ⟨i,hi⟩ := reserve ha hb hc
  obtain ⟨d,hd,ho⟩ := normalize hi
  refine ⟨d,hd,flip_zero (ho _ ?_),flip_zero (ho _ ?_),flip_zero (ho _ ?_)⟩
  · rw [residual_ip,ha,flip_zero hab,flip_zero hac]; ring
  · rw [residual_ip,hb,hab,flip_zero hbc]; ring
  · rcases hc with rfl|hc
    · simp [ip]
    rw [residual_ip,hc,hac,hbc]; ring

def four (a b c d : Col) : Amp := fun i j => (![a,b,c,d] : I → Col) j i

theorem complete {a b : Col} (ha : ip a a=1) (hb : ip b b=1) (hab : ip a b=0) :
    ∃ c d, Ortho (four a b c d) := by
  obtain ⟨c,hc,hac,hbc,_⟩ := extend (c:=0) ha hb (Or.inl rfl) hab (by simp [ip]) (by simp [ip])
  obtain ⟨d,hd,had,hbd,hcd⟩ := extend ha hb (Or.inr hc) hab hac hbc
  refine ⟨c,d,?_⟩
  intro j k
  change ip ((![a,b,c,d] : I → Col) j) ((![a,b,c,d] : I → Col) k) = _
  have case4 : ∀ l : I, l=0 ∨ l=1 ∨ l=2 ∨ l=3 := by decide
  rcases case4 j with rfl|rfl|rfl|rfl <;> rcases case4 k with rfl|rfl|rfl|rfl <;>
    norm_num [ha,hb,hc,hd,hab,hac,had,hbc,hbd,hcd,flip_zero hab,flip_zero hac,flip_zero had,
      flip_zero hbc,flip_zero hbd,flip_zero hcd]
  all_goals rfl

#print axioms complete
end Star4
