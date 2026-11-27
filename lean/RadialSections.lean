import ClosedImage

noncomputable section
namespace FourState.RadialSections

def along (d : Table) (t : ℝ) : Table := fun i j => 1/4+t*d i j
def star : Prop := ∀ b : Table, Unistochastic b → ∀ s : ℝ, 0≤s → s≤1 →
  Unistochastic (fun i j => mix s (b i j))
def initialRadii : Prop := ∀ (d : Table) (r t : ℝ), 0≤r → r≤t →
  Unistochastic (along d t) → Unistochastic (along d r)

/-- The global conjecture is equivalent to downward closure on every ray,
    including rays tangent to the actual boundary. -/
theorem starIffInitialRadii : star ↔ initialRadii := by
  constructor
  · intro h d r t hr hrt feasible
    by_cases e : t=0
    · have : r=0 := by linarith
      simpa only [this,e] using feasible
    have ht : 0<t := lt_of_le_of_ne (hr.trans hrt) (Ne.symm e)
    have u := h _ feasible (r/t) (div_nonneg hr ht.le) ((div_le_one ht).mpr hrt)
    have eq : (fun i j => mix (r/t) (along d t i j))=along d r := by
      funext i j; dsimp [mix,along]; field_simp; ring
    rwa [eq] at u
  · intro h b hb s hs h1
    let d : Table := fun i j => b i j-1/4
    have endpt : along d 1=b := by funext i j; dsimp [along,d]; ring
    have u := h d s 1 hs h1 (endpt.symm ▸ hb)
    have eq : along d s=(fun i j => mix s (b i j)) := by funext i j; dsimp [along,d,mix]; ring
    rwa [eq] at u

/-- The previously derived S3 criterion specialized to the three-cycle example. -/
theorem cycleThreshold (t : ℝ) (ht : 0≤t) :
    S3Region ((1-t)/4) ((1+t)/4) ↔ t≤2/3 := by
  unfold S3Region
  constructor
  · rintro (h|h)
    · nlinarith only [h,sq_nonneg t]
    · linarith only [h.2]
  · intro h; right; constructor <;> linarith

/-- Direction ratios are scale invariant; even the smallest old-box coordinate
    is more than one hundredth of its largest possible coordinate. -/
theorem boxRatio : (192/441+4/100000 : ℝ)/100 < 8/441-4/100000 := by norm_num

/-- Derivative of (D²-L-R)²-4LR along a differentiable real branch. -/
def eliminantSlope (d l r dd dl dr : ℝ) :=
  2*(d^2-l-r)*(2*d*dd-dl-dr)-4*(dl*r+l*dr)

/-- At a simple zero the two nonzero radicands are both positive.
    The possible simultaneous negative zero would necessarily be multiple. -/
theorem simpleSign (d l r dd dl dr : ℝ) (hl : l≠0) (hr : r≠0)
    (root : eliminant d l r=0) (simple : eliminantSlope d l r dd dl dr≠0) :
    0<l ∧ 0<r := by
  have left (a b da db : ℝ) (ha : a≠0) (h : eliminant d a b=0)
      (hs : eliminantSlope d a b dd da db≠0) : 0<a := by
    by_contra! neg
    have id : eliminant d a b=(d^2+a-b)^2-4*d^2*a := by unfold eliminant; ring
    rw [id] at h
    have h0 : d^2*a=0 := by
      have nn := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg d) neg
      nlinarith only [nn,h,sq_nonneg (d^2+a-b)]
    obtain hd|_ := mul_eq_zero.mp h0
    · have zd : d=0 := by nlinarith only [hd,sq_nonneg d]
      have ab : a=b := by rw [zd] at h; norm_num at h; nlinarith
      apply hs; rw [zd,ab]; unfold eliminantSlope; ring
    · contradiction
  refine ⟨left l r dl dr hl root simple, left r l dr dl hr ?_ ?_⟩
  · convert root using 1; unfold eliminant; ring
  · convert simple using 1; unfold eliminantSlope; ring

#print axioms starIffInitialRadii
#print axioms cycleThreshold
#print axioms boxRatio
#print axioms simpleSign
end FourState.RadialSections
