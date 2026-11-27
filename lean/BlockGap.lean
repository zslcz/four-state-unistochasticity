import ClosedImage

noncomputable section
namespace FourState.BlockGap

structure Block where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

def rows (q : Block) := q.a+q.b
def mass (q : Block) := rows q+(q.c+q.d)
def mapped (s : ℝ) (q : Block) : Block :=
  ⟨mix s q.a, mix s q.b, mix s q.c, mix s q.d⟩
def center (q : Block) := (q.a+q.c-q.b-q.d)^2+4*(q.a*q.b+q.c*q.d)
def form (q : Block) (h x y : ℝ) :=
  4*q.a*q.b*x^2+(h-center q)*x*y+4*q.c*q.d*y^2
def allowed (q : Block) (h : ℝ) := ∀ x y, 0 ≤ form q h x y

theorem middlePositive (u v k : ℝ) (hu : 0≤u) (hv : 0≤v)
    (hu1 : u≤1) (hv1 : v≤1) (hk1 : k≤1)
    (hm : u+v=k ∨ u+v=2-k) (x y : ℝ) :
    0 ≤ u*x^2+(k-u-v)*x*y+v*y^2 := by
  rcases hm with hm|hm
  · have hz : k-u-v=0 := by linarith
    rw [hz]; nlinarith only [mul_nonneg hu (sq_nonneg x),mul_nonneg hv (sq_nonneg y)]
  · have ha : 0≤1-v := by linarith
    have hb : 0≤1-u := by linarith
    have hc : 0≤1-k := by linarith
    have id : u*x^2+(k-u-v)*x*y+v*y^2 =
        (1-v)*x^2+(1-u)*y^2+(1-k)*(x-y)^2 := by
      have he : k=2-u-v := by linarith
      rw [he]; ring
    rw [id]; positivity

private theorem transportWithMiddle (q : Block) (s k h z : ℝ)
    (hs : 0≤s) (hs1 : s≤1)
    (middle : ∀ x y : ℝ, 0≤rows q*x^2+(k-rows q-(q.c+q.d))*x*y+(q.c+q.d)*y^2)
    (hz : 0≤z) (hz1 : z≤1) (hh : allowed q h) :
    allowed (mapped s q) (s^2*h+s*(1-s)*k+(1-s)^2*z) := by
  intro x y
  have hmid := middle x y
  have hflat : 0≤(z*(x+y)^2+(1-z)*(x-y)^2)/4 := by
    have hp : 0≤1-z := by linarith
    positivity
  have hmix : 0≤1-s := by linarith
  have id : form (mapped s q) (s^2*h+s*(1-s)*k+(1-s)^2*z) x y =
      s^2*form q h x y+s*(1-s)*(rows q*x^2+(k-rows q-(q.c+q.d))*x*y+(q.c+q.d)*y^2)
      +(1-s)^2*((z*(x+y)^2+(1-z)*(x-y)^2)/4) := by
    dsimp [form,mapped,mix,rows,center]; ring
  rw [id]
  exact add_nonneg (add_nonneg (mul_nonneg (sq_nonneg s) (hh x y))
    (mul_nonneg (mul_nonneg hs hmix) hmid)) (mul_nonneg (sq_nonneg _) hflat)

theorem blockTransport (q : Block) (s k h z : ℝ)
    (hs : 0≤s) (hs1 : s≤1) (hk1 : k≤1)
    (hu : 0≤rows q) (hu1 : rows q≤1) (hv : 0≤q.c+q.d) (hv1 : q.c+q.d≤1)
    (hm : mass q=k ∨ mass q=2-k) (hz : 0≤z) (hz1 : z≤1) (hh : allowed q h) :
    allowed (mapped s q) (s^2*h+s*(1-s)*k+(1-s)^2*z) :=
  transportWithMiddle q s k h z hs hs1
    (middlePositive _ _ k hu hv hu1 hv1 hk1 hm) hz hz1 hh

/-- Each row contributes at least 2*b, and its complementary pair of columns
    contributes at least 2*b as well. The mixed Gram matrix can be shifted. -/
theorem widenedMiddle (u v k b e : ℝ) (hb : 0≤b) (hk : k≤1)
    (hu : 2*b≤u) (hv : 2*b≤v) (hu1 : 2*b≤1-u) (hv1 : 2*b≤1-v)
    (hm : u+v=k ∨ u+v=2-k) (he : e=4*b ∨ e= -(4*b)) (x y : ℝ) :
    0≤u*x^2+(k+e-u-v)*x*y+v*y^2 := by
  have core : 0≤2*b*(x^2+y^2)+e*x*y := by
    rcases he with he|he
    · rw [he]; nlinarith only [mul_nonneg hb (sq_nonneg (x+y))]
    · rw [he]; nlinarith only [mul_nonneg hb (sq_nonneg (x-y))]
  rcases hm with hm|hm
  · have hz : k+e-u-v=e := by linarith
    rw [hz]
    nlinarith only [core,mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg x),
      mul_nonneg (sub_nonneg.mpr hv) (sq_nonneg y)]
  · have h1 := mul_nonneg (sub_nonneg.mpr hk) (sq_nonneg (x-y))
    have h2 := mul_nonneg (sub_nonneg.mpr hv1) (sq_nonneg x)
    have h3 := mul_nonneg (sub_nonneg.mpr hu1) (sq_nonneg y)
    have eq : k=2-u-v := by linarith
    rw [eq] at h1 ⊢
    nlinarith only [core,h1,h2,h3]

def radius (q : Block) := 2*Real.sqrt (4*q.a*q.b)*Real.sqrt (4*q.c*q.d)
def low (q : Block) := center q-radius q
def high (q : Block) := center q+radius q

theorem intervalSpec (q : Block) (hu : 0≤4*q.a*q.b) (hv : 0≤4*q.c*q.d) (h : ℝ) :
    allowed q h ↔ low q≤h ∧ h≤high q := by
  let A := 4*q.a*q.b
  let C := 4*q.c*q.d
  let e := h-center q
  have ha : 0≤A := hu
  have hc : 0≤C := hv
  have ra := Real.sq_sqrt ha
  have rc := Real.sq_sqrt hc
  change (∀ x y : ℝ, 0≤A*x^2+e*x*y+C*y^2) ↔
    center q-2*Real.sqrt A*Real.sqrt C≤h ∧ h≤center q+2*Real.sqrt A*Real.sqrt C
  constructor
  · intro hp
    have det : 0≤4*A*C-e^2 := by
      rcases lt_or_eq_of_le ha with ha'|ha'
      · apply nonneg_of_mul_nonneg_left _ ha'
        nlinarith only [hp (-e) (2*A)]
      · rcases lt_or_eq_of_le hc with hc'|hc'
        · apply nonneg_of_mul_nonneg_left _ hc'
          nlinarith only [hp (2*C) (-e)]
        · have e0 : e=0 := by nlinarith only [hp 1 1,hp 1 (-1),ha',hc']
          rw [← ha',← hc',e0]; norm_num
    have r0 : 0≤2*Real.sqrt A*Real.sqrt C := by positivity
    have rsq : (2*Real.sqrt A*Real.sqrt C)^2=4*A*C := by
      rw [mul_pow,mul_pow,ra,rc]; ring
    have bound : |e|≤2*Real.sqrt A*Real.sqrt C := by
      by_contra! h'
      have hsum : 0 < abs e + 2*Real.sqrt A*Real.sqrt C := by linarith
      have bad := mul_pos (sub_pos.mpr h') hsum
      nlinarith only [bad,sq_abs e,rsq,det]
    rcases abs_le.mp bound with ⟨hl,hr⟩
    dsimp [e] at hl hr; constructor <;> linarith
  · rintro ⟨hl,hr⟩ x y
    have minus : 0≤e+2*Real.sqrt A*Real.sqrt C := by dsimp [e]; linarith
    have plus : 0≤2*Real.sqrt A*Real.sqrt C-e := by dsimp [e]; linarith
    have id1 : A*x^2+e*x*y+C*y^2 =
        (Real.sqrt A*x-Real.sqrt C*y)^2+(e+2*Real.sqrt A*Real.sqrt C)*(x*y) := by
      linear_combination -x^2*ra-y^2*rc
    have id2 : A*x^2+e*x*y+C*y^2 =
        (Real.sqrt A*x+Real.sqrt C*y)^2+(2*Real.sqrt A*Real.sqrt C-e)*(-(x*y)) := by
      linear_combination -x^2*ra-y^2*rc
    rcases le_total 0 (x*y) with pos|neg
    · rw [id1]; exact add_nonneg (sq_nonneg _) (mul_nonneg minus pos)
    · rw [id2]; exact add_nonneg (sq_nonneg _) (mul_nonneg plus (neg_nonneg.mpr neg))

def proper (q : Block) := 0≤q.a ∧ 0≤q.b ∧ 0≤q.c ∧ 0≤q.d ∧ rows q≤1 ∧ q.c+q.d≤1

theorem transportEndpoints (q : Block) (s k : ℝ) (hs : 0≤s) (hs1 : s≤1) (hk1 : k≤1)
    (hq : proper q) (hm : mass q=k ∨ mass q=2-k) :
    low (mapped s q)≤s^2*low q+s*(1-s)*k ∧
    s^2*high q+s*(1-s)*k+(1-s)^2≤high (mapped s q) := by
  obtain ⟨ha,hb,hc,hd,hu1,hv1⟩ := hq
  have hu : 0≤rows q := add_nonneg ha hb
  have hv : 0≤q.c+q.d := add_nonneg hc hd
  have prod1 : 0≤4*q.a*q.b := by positivity
  have prod2 : 0≤4*q.c*q.d := by positivity
  have nn (z : ℝ) (hz : 0≤z) : 0≤mix s z := by
    unfold mix; have : 0≤1-s := by linarith
    positivity
  have pa : 0≤4*(mapped s q).a*(mapped s q).b :=
    mul_nonneg (mul_nonneg (by norm_num) (nn _ ha)) (nn _ hb)
  have pc : 0≤4*(mapped s q).c*(mapped s q).d :=
    mul_nonneg (mul_nonneg (by norm_num) (nn _ hc)) (nn _ hd)
  have ord : low q ≤ high q := by
    have r : 0≤radius q := by unfold radius; positivity
    unfold low high; linarith
  have atLo := (intervalSpec q prod1 prod2 _).mpr (And.intro (le_refl (low q)) ord)
  have atHi := (intervalSpec q prod1 prod2 _).mpr (And.intro ord (le_refl (high q)))
  have trLo := blockTransport q s k (low q) 0 hs hs1 hk1 hu hu1 hv hv1 hm
    (by norm_num) (by norm_num) atLo
  have trHi := blockTransport q s k (high q) 1 hs hs1 hk1 hu hu1 hv hv1 hm
    (by norm_num) (by norm_num) atHi
  constructor
  · simpa using ((intervalSpec _ pa pc _).mp trLo).1
  · simpa using ((intervalSpec _ pa pc _).mp trHi).2

theorem pairSlack (q r : Block) (s k : ℝ) (hs : 0≤s) (hs1 : s≤1) (hk1 : k≤1)
    (hq : proper q) (hr : proper r)
    (mq : mass q=k ∨ mass q=2-k) (mr : mass r=k ∨ mass r=2-k) :
    s^2*(high q-low r)+(1-s)^2 ≤ high (mapped s q)-low (mapped s r) := by
  have h1 := (transportEndpoints q s k hs hs1 hk1 hq mq).2
  have h2 := (transportEndpoints r s k hs hs1 hk1 hr mr).1
  nlinarith only [h1,h2]

def rowFloor (q : Block) (b : ℝ) := 2*b≤rows q ∧ 2*b≤q.c+q.d ∧
  2*b≤1-rows q ∧ 2*b≤1-(q.c+q.d)

theorem sharpPairSlack (q r : Block) (s k b : ℝ)
    (hs : 0≤s) (hs1 : s≤1) (hk1 : k≤1) (hb : 0≤b)
    (hq : proper q) (hr : proper r) (fq : rowFloor q b) (fr : rowFloor r b)
    (mq : mass q=k ∨ mass q=2-k) (mr : mass r=k ∨ mass r=2-k) :
    s^2*(high q-low r)+8*b*s*(1-s)+(1-s)^2 ≤ high (mapped s q)-low (mapped s r) := by
  have shift (a : Block) (ha : proper a) (fa : rowFloor a b) (ma : mass a=k ∨ mass a=2-k)
      (e z h : ℝ) (he : e=4*b ∨ e= -(4*b)) (hz : 0≤z) (hz1 : z≤1)
      (hh : h=low a ∨ h=high a) :
      low (mapped s a)≤s^2*h+s*(1-s)*(k+e)+(1-s)^2*z ∧
      s^2*h+s*(1-s)*(k+e)+(1-s)^2*z≤high (mapped s a) := by
    obtain ⟨aa,ab,ac,ad,_,_⟩ := ha
    obtain ⟨u,v,u1,v1⟩ := fa
    have ord : low a≤high a := by
      have rr : 0≤radius a := by unfold radius; positivity
      unfold low high; linarith
    have hmem : allowed a h := by
      apply (intervalSpec a (by positivity) (by positivity) h).mpr
      rcases hh with z|z <;> rw [z] <;> exact ⟨by linarith,by linarith⟩
    have nn (p : ℝ) (hp : 0≤p) : 0≤mix s p := by
      unfold mix; have : 0≤1-s := by linarith
      positivity
    have pa : 0≤4*(mapped s a).a*(mapped s a).b :=
      mul_nonneg (mul_nonneg (by norm_num) (nn _ aa)) (nn _ ab)
    have pc : 0≤4*(mapped s a).c*(mapped s a).d :=
      mul_nonneg (mul_nonneg (by norm_num) (nn _ ac)) (nn _ ad)
    apply (intervalSpec _ pa pc _).mp
    exact transportWithMiddle a s (k+e) h z hs hs1
      (widenedMiddle _ _ k b e hb hk1 u v u1 v1 ma he) hz hz1 hmem
  have hi := (shift q hq fq mq (4*b) 1 _ (Or.inl rfl) (by norm_num) (by norm_num) (Or.inr rfl)).2
  have lo := (shift r hr fr mr (-(4*b)) 0 _ (Or.inr rfl) (by norm_num) (by norm_num) (Or.inl rfl)).1
  nlinarith only [lo,hi]

/-- Saying that c bounds every endpoint difference from below is equivalent
    to c ≤ G for the nine partitions with four blocks each. -/
theorem globalTransport {ι κ : Type*} (blocks : ι → κ → Block) (k : ι → ℝ) (s c : ℝ)
    (hs : 0≤s) (hs1 : s≤1) (hk : ∀ i, k i≤1)
    (hb : ∀ i j, proper (blocks i j))
    (hm : ∀ i j, mass (blocks i j)=k i ∨ mass (blocks i j)=2-k i)
    (lower : ∀ i j l, c≤high (blocks i j)-low (blocks i l)) :
    ∀ i j l, s^2*c+(1-s)^2≤high (mapped s (blocks i j))-low (mapped s (blocks i l)) := by
  intro i j l
  have h := pairSlack _ _ s (k i) hs hs1 (hk i) (hb i j) (hb i l) (hm i j) (hm i l)
  exact le_trans (add_le_add_right (mul_le_mul_of_nonneg_left (lower i j l) (sq_nonneg s)) _) h

#print axioms blockTransport
#print axioms intervalSpec
#print axioms pairSlack
#print axioms sharpPairSlack
#print axioms globalTransport
end FourState.BlockGap
