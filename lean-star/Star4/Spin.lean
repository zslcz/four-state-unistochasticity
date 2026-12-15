import Star4.Born
import Star4.Align

open ComplexConjugate
noncomputable section
namespace Star4
set_option maxHeartbeats 1500000

theorem spin {A B x y : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (he : x^2+y^2=4*A*B) :
    ∃ a b : ℂ, Complex.normSq a=A ∧ Complex.normSq b=B ∧
      2*(a*conj b).re=x ∧ 2*(a*conj b).im=y := by
  rcases ha.eq_or_lt with hz|hp
  · rw [← hz,mul_zero,zero_mul] at he
    have hx : x=0 := sq_eq_zero_iff.mp (by linarith only [he,sq_nonneg x,sq_nonneg y])
    have hy : y=0 := sq_eq_zero_iff.mp (by linarith only [he,sq_nonneg x,sq_nonneg y])
    refine ⟨0,Real.sqrt B,by simp [hz.symm],?_,by simp [hx],by simp [hy]⟩
    rw [Complex.normSq_ofReal,← pow_two,Real.sq_sqrt hb]
  let t := Real.sqrt A
  have ht : t ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  have ht2 : t^2=A := Real.sq_sqrt ha
  refine ⟨(t:ℂ),⟨x/(2*t),-y/(2*t)⟩,?_,?_,?_,?_⟩
  · rw [Complex.normSq_ofReal,← pow_two,ht2]
  · simp only [Complex.normSq_apply]
    rw [← ht2] at he
    field_simp [ht]
    linarith only [he]
  · simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im,Complex.ofReal_re,
       Complex.ofReal_im,zero_mul,sub_zero]
    field_simp [ht]
    ring
  · simp only [Complex.mul_im,Complex.conj_re,Complex.conj_im,Complex.ofReal_re,
       Complex.ofReal_im,zero_mul,add_zero]
    field_simp [ht]
    ring

def twist (U : Amp) (α β : ℂ) : Amp := fun i =>
  ![U i 0,U i 1,U i 2*α+U i 3*β,U i 3*conj α-U i 2*conj β]

lemma twist_unitary {U : Amp} (hu : Ortho U) {α β : ℂ}
    (hn : Complex.normSq α+Complex.normSq β=1) : Ortho (twist U α β) := by
  have he : α*conj α + β*conj β=1 := by
    rw [Complex.mul_conj,Complex.mul_conj,← Complex.ofReal_add,hn,Complex.ofReal_one]
  have hr : Ortho (fun i j => twist U α β j i) := by
    intro i j
    rw [← hu.rows i j,Fin.sum_univ_four,Fin.sum_univ_four]
    change U i 0 * conj (U j 0) + U i 1 * conj (U j 1) +
      (U i 2*α+U i 3*β)*conj (U j 2*α+U j 3*β) +
      (U i 3*conj α-U i 2*conj β)*conj (U j 3*conj α-U j 2*conj β) = _
    simp only [map_add,map_sub,map_mul,starRingEnd_self_apply]
    -- Ring normalization over the complex numbers, with the norm equation as input.
    calc
      _ = U i 0*conj (U j 0)+U i 1*conj (U j 1)+
          (U i 2*conj (U j 2)+U i 3*conj (U j 3))*(α*conj α+β*conj β) := by ring
      _ = _ := by rw [he]; ring
  exact fun i j => hr.rows i j

lemma twist_formula (c d α β : ℂ) :
    Complex.normSq (c*α+d*β) - Complex.normSq (d*conj α-c*conj β) =
      2*(α*conj β).re*(2*(c*conj d).re) + (-(2*(α*conj β).im))*(2*(c*conj d).im) +
      (Complex.normSq α-Complex.normSq β)*(Complex.normSq c-Complex.normSq d) := by
  simp only [Complex.normSq_apply,Complex.mul_re,Complex.mul_im,Complex.conj_re,
    Complex.conj_im,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im]
  ring

theorem turn {U : Amp} (hu : Ortho U) {e : V3} (he : e.dot e=1) :
    ∃ V : Amp, Ortho V ∧ (∀ i, V i 0=U i 0) ∧ (∀ i, V i 1=U i 1) ∧
      ∀ i, diff (born V) 2 3 i =
        e.x*realPart U 2 3 i+e.y*imagPart U 2 3 i+e.z*diff (born U) 2 3 i := by
  change e.x*e.x+e.y*e.y+e.z*e.z=1 at he
  have h1 : 0 ≤ (1+e.z)/2 := by nlinarith only [he,sq_nonneg (e.z+1),sq_nonneg e.x,sq_nonneg e.y]
  have h2 : 0 ≤ (1-e.z)/2 := by nlinarith only [he,sq_nonneg (e.z-1),sq_nonneg e.x,sq_nonneg e.y]
  obtain ⟨α,β,ha,hb,hx,hy⟩ := spin (x:=e.x) (y:= -e.y) h1 h2 (by linarith only [he])
  refine ⟨twist U α β,twist_unitary hu (by linarith only [ha,hb]),fun i => rfl,fun i => rfl,?_⟩
  intro i
  have hz : Complex.normSq α-Complex.normSq β=e.z := by linarith only [ha,hb]
  exact (twist_formula (U i 2) (U i 3) α β).trans (by rw [hx,hy,neg_neg,hz]; rfl)

#print axioms turn
end Star4
