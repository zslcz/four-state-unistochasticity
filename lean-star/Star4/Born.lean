import Star4.Shape
open ComplexConjugate Set
noncomputable section
namespace Star4
set_option maxHeartbeats 1600000

def realPart (U : Amp) (j k : I) : Row := fun i => 2*(U i j * conj (U i k)).re
def imagPart (U : Amp) (j k : I) : Row := fun i => 2*(U i j * conj (U i k)).im
def massOf (B : Table) (j k : I) : Row := fun i => B i j+B i k

theorem bloch_norm (a b : ℂ) :
    (2*(a*conj b).re)^2+(2*(a*conj b).im)^2+(Complex.normSq a-Complex.normSq b)^2 =
    (Complex.normSq a+Complex.normSq b)^2 := by
  simp only [Complex.normSq_apply,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im]
  ring

theorem bloch_frame {U : Amp} (hu : Ortho U) {j k : I} (hne : j ≠ k) :
    Frame (realPart U j k) (imagPart U j k) (diff (born U) j k) (massOf (born U) j k) := by
  have e := hu j k
  rw [if_neg hne,Fin.sum_univ_four] at e
  have hj := col_norm hu j
  have hk := col_norm hu k
  rw [Fin.sum_univ_four] at hj hk
  constructor
  · have h := congrArg Complex.re e
    simp only [Complex.add_re,Complex.zero_re] at h
    simp only [Closed,realPart]
    linarith only [h]
  · have h := congrArg Complex.im e
    simp only [Complex.add_im,Complex.zero_im] at h
    simp only [Closed,imagPart]
    linarith only [h]
  · simp only [Closed,diff]
    linarith only [hj,hk]
  · simp only [massOf]
    linarith only [hj,hk]
  · intro i
    exact bloch_norm _ _

def diagonal (U : Amp) (j k i : I) : ℝ :=
  (realPart U j k 0+realPart U j k i)^2+
  (imagPart U j k 0+imagPart U j k i)^2+
  (diff (born U) j k 0+diff (born U) j k i)^2

theorem bloch_diagonal (U : Amp) (j k i : I) :
    diagonal U j k i = (massOf (born U) j k 0-massOf (born U) j k i)^2 +
    4*Complex.normSq (U 0 j*conj (U i j)+U 0 k*conj (U i k)) := by
  simp only [diagonal,realPart,imagPart,diff,massOf,born,Complex.normSq_apply,
    Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,Complex.add_re,Complex.add_im]
  ring

lemma mass_complement {U : Amp} (hu : Ortho U) (i : I) :
    massOf (born U) 2 3 i = 1-massOf (born U) 0 1 i := by
  have h := row_norm (B:=born U) ⟨U,hu,rfl⟩ i
  rw [Fin.sum_univ_four] at h
  unfold massOf
  linarith only [h]

theorem diagonal_complement {U : Amp} (hu : Ortho U) {i : I} (hi : (0:I) ≠ i) :
    diagonal U 0 1 i = diagonal U 2 3 i := by
  have h := hu.rows 0 i
  rw [Fin.sum_univ_four,if_neg hi,add_assoc (_+_) _ _] at h
  have he := eq_neg_of_add_eq_zero_left h
  rw [bloch_diagonal,bloch_diagonal,he,Complex.normSq_neg,mass_complement hu,mass_complement hu]
  ring

def shapeU (U : Amp) (j k : I) :=
  shapeOf (lift3 (realPart U j k)) (lift3 (imagPart U j k))
    (lift3 (diff (born U) j k)) (weights (massOf (born U) j k))

theorem weights_complement {U : Amp} (hu : Ortho U) :
    weights (massOf (born U) 2 3) = neg3 (dCol (born U)) := by
  change _ = neg3 (weights (massOf (born U) 0 1))
  simp only [weights,mass_complement hu,neg3]
  congr 1 <;> ring

lemma shapeU_eq (U : Amp) (j k : I) :
    shapeU U j k =
      (diagonal U j k 1-(weights (massOf (born U) j k)).x^2,
       diagonal U j k 2-(weights (massOf (born U) j k)).y^2) := rfl

theorem shared_shape {U : Amp} (hu : Ortho U) :
    shapeU U 0 1 = shapeU U 2 3 := by
  rw [shapeU_eq,shapeU_eq,weights_complement hu,
      diagonal_complement hu (i:=1) (by decide),diagonal_complement hu (i:=2) (by decide)]
  simp only [neg3,neg_sq]
  rfl

/-- Necessity of (5), with the same explicit shape for both column pairs.
    Holds even at zero entries. -/
theorem fits_born {U : Amp} (hu : Ortho U) : Fits (born U) 1 (shapeU U 0 1) := by
  have ha := shape_frame (bloch_frame hu (j:=0) (k:=1) (by decide))
  have hb := shape_frame (bloch_frame hu (j:=2) (k:=3) (by decide))
  change Plus (born U) (shapeU U 0 1) =
    gram (lift3 (realPart U 0 1)) (lift3 (imagPart U 0 1)) (fCol (born U)) at ha
  change pencil (weights (massOf (born U) 2 3)) (shapeU U 2 3) =
    gram (lift3 (realPart U 2 3)) (lift3 (imagPart U 2 3)) (gCol (born U)) at hb
  rw [weights_complement hu,← shared_shape hu] at hb
  change Minus (born U) (shapeU U 0 1) = _ at hb
  simp only [Fits,Sym.joint,mem_inter_iff,Sym.region,mem_setOf_eq,Sym.shift_zero,ha,hb]
  exact ⟨⟨(gram_block _ _ _).1,(gram_block _ _ _).1⟩,
    (gram_block _ _ _).2,(gram_block _ _ _).2⟩

theorem necessary {B : Table} (h : B ∈ feasible) : ∃ z, Fits B 1 z := by
  obtain ⟨U,hu,rfl⟩ := h
  exact ⟨_,fits_born hu⟩

#print axioms shared_shape
#print axioms necessary
end Star4
