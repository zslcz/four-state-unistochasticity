import GeneralSigns

/- Generated rational data; use python/make_lean_certificate.py to regenerate.
   The ring tactic rederives every identity from the sixteen original entries. -/
noncomputable section
namespace FourState.Ray
open FourState

def homogeneous (u v : ℝ) : List ℕ → ℝ
  | [] => 0
  | i::is => (i:ℝ)*v^is.length + u*homogeneous u v is

theorem homogeneousNonnegative (u v : ℝ) (hu : 0≤u) (hv : 0≤v) (l : List ℕ) :
    0≤homogeneous u v l := by
  induction l with
  | nil => exact le_rfl
  | cons i is ih =>
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hv _)) (mul_nonneg hu ih)

structure Data where
  x : ℝ
  u : ℝ
  left12 : ℝ
  left34 : ℝ
  right12 : ℝ
  right34 : ℝ
  negativeF : ℝ

def ray (t : ℝ) : Data :=
  let b := fun (n:ℝ) => (1-t)/4+t*n/441
  let l1 := b 116 * b 169
  let l2 := b 113 * b 100
  let l3 := b 68 * b 136
  let l4 := b 144 * b 36
  let h1 := b 8 * b 148
  let h2 := b 212 * b 16
  let h3 := b 185 * b 52
  let h4 := b 36 * b 225
  let x := (1-t)/8+t/40
  let u := x+h1+h2-l1-l2+(b 116*b 113+b 169*b 100-b 8*b 212-b 148*b 16)
  let a := tri x l1 l2
  let d := tri x l3 l4
  let e := tri u h1 h2
  let f := tri u h3 h4
  let c := -(x+l1-l2)*(x+l3-l4)*u+(u+h1-h2)*(u+h3-h4)*x+
      2*x*u*(b 116*b 68+b 169*b 136-b 8*b 185-b 148*b 52)
  ⟨x,u,a,d,e,f,-eliminant c (u^2*a*d) (x^2*e*f)⟩

def coeff_x : List ℕ := [4, 0]
theorem identity_x (t : ℝ) :
    40*(ray t).x = (1+homogeneous t (1-t) coeff_x) := by
  norm_num [coeff_x,ray,tri,eliminant,homogeneous]
  ring

theorem positive_x (t : ℝ) (ht : 0<t) (ht1 : t≤1) : 0<(ray t).x := by
  have h := homogeneousNonnegative t (1-t) ht.le (sub_nonneg.mpr ht1) coeff_x
  have hh := identity_x t

  linarith only [h,hh]

def coeff_u : List ℕ := [324134, 388960, 59706]
theorem identity_u (t : ℝ) :
    2593080*(ray t).u = (1+homogeneous t (1-t) coeff_u) := by
  norm_num [coeff_u,ray,tri,eliminant,homogeneous]
  ring

theorem positive_u (t : ℝ) (ht : 0<t) (ht1 : t≤1) : 0<(ray t).u := by
  have h := homogeneousNonnegative t (1-t) ht.le (sub_nonneg.mpr ht1) coeff_u
  have hh := identity_u t

  linarith only [h,hh]

def coeff_left12 : List ℕ := [105063498224, 474572536196, 674115314790, 341592995768, 36962904550]
theorem identity_left12 (t : ℝ) :
    6724063886400*(ray t).left12 = (1+homogeneous t (1-t) coeff_left12) := by
  norm_num [coeff_left12,ray,tri,eliminant,homogeneous]
  ring

theorem positive_left12 (t : ℝ) (ht : 0<t) (ht1 : t≤1) : 0<(ray t).left12 := by
  have h := homogeneousNonnegative t (1-t) ht.le (sub_nonneg.mpr ht1) coeff_left12
  have hh := identity_left12 t

  linarith only [h,hh]

def coeff_left34 : List ℕ := [945571484024, 3293419046396, 3701977729878, 1517638696304, 160291370398]
theorem identity_left34 (t : ℝ) :
    60516574977600*(ray t).left34 = (1+homogeneous t (1-t) coeff_left34) := by
  norm_num [coeff_left34,ray,tri,eliminant,homogeneous]
  ring

theorem positive_left34 (t : ℝ) (ht : 0<t) (ht1 : t≤1) : 0<(ray t).left34 := by
  have h := homogeneousNonnegative t (1-t) ht.le (sub_nonneg.mpr ht1) coeff_left34
  have hh := identity_left34 t

  linarith only [h,hh]

def coeff_right12 : List ℕ := [45027213524, 156829478396, 135506618598, 26653364384, 1223231458]
theorem identity_right12 (t : ℝ) :
    2881741665600*(ray t).right12 = (1+homogeneous t (1-t) coeff_right12) := by
  norm_num [coeff_right12,ray,tri,eliminant,homogeneous]
  ring

theorem positive_right12 (t : ℝ) (ht : 0<t) (ht1 : t≤1) : 0<(ray t).right12 := by
  have h := homogeneousNonnegative t (1-t) ht.le (sub_nonneg.mpr ht1) coeff_right12
  have hh := identity_right12 t

  linarith only [h,hh]

def coeff_right34 : List ℕ := [945571484024, 4271152825796, 5131039676358, 2035784078744, 218140956958]
theorem identity_right34 (t : ℝ) :
    60516574977600*(ray t).right34 = (1+homogeneous t (1-t) coeff_right34) := by
  norm_num [coeff_right34,ray,tri,eliminant,homogeneous]
  ring

theorem positive_right34 (t : ℝ) (ht : 0<t) (ht1 : t≤1) : 0<(ray t).right34 := by
  have h := homogeneousNonnegative t (1-t) ht.le (sub_nonneg.mpr ht1) coeff_right34
  have hh := identity_right34 t

  linarith only [h,hh]

def coeff_negativeF : List ℕ := [800956532954172593203605828485583351148534065825673828124, 12159412208202565901146593099117979403143220906118210937480, 83891202953092264981267105314858130022670310823862110156060, 350132749843260084860958583142517984866865051394507904061360, 991394773752100766796430595306163628212100517656161041385780, 2022426967825999669850234378280411604638480040274608768634496, 3079135371649111372941811358629913443234235308316425862676240, 3574924079033860822110322706881618831926099121270142405376480, 3206330672588514733873406521619107956172526547041395987105080, 2237326221251162455173912022150527434366741795417384140292560, 1218029103046495436680568443455968754648295390628149635933608, 517133132212603682565045636918218785491567239887886620594240, 170678851673209974925628868105786643177661727605118149929800, 43531576071369515678718755700967814013818216799825335421120, 8498979726053941601062486002683699587115485092081919372560, 1251750194420178019953281433629921569620696189592904157984, 135950489737094789482146623215383363990654368207789340780, 10499554647936768239125304015736960602256751632131608680, 542212678438017334354477670094436283239756314644707100, 16656048198845944313374135749631908245294008997662480, 227626912574279910921308526662818168832164604311748]
theorem identity_negativeF (t : ℝ) :
    21186858576107655484889266732179771557598258253177946817120000000000*(ray t).negativeF = t^4*(1+homogeneous t (1-t) coeff_negativeF) := by
  norm_num [coeff_negativeF,ray,tri,eliminant,homogeneous]
  ring

theorem positive_negativeF (t : ℝ) (ht : 0<t) (ht1 : t≤1) : 0<(ray t).negativeF := by
  have h := homogeneousNonnegative t (1-t) ht.le (sub_nonneg.mpr ht1) coeff_negativeF
  have hh := identity_negativeF t

  have hp : 0<t^4*(1+homogeneous t (1-t) coeff_negativeF) :=
    mul_pos (pow_pos ht _) (by linarith)
  linarith only [hh,hp]

theorem strictCertificate (t : ℝ) (h : 0<t) (k : t≤1) :
    0<(ray t).x ∧ 0<(ray t).u ∧ 0<(ray t).left12 ∧ 0<(ray t).left34 ∧ 0<(ray t).right12 ∧ 0<(ray t).right34 ∧ 0<(ray t).negativeF :=
  ⟨positive_x t h k, positive_u t h k, positive_left12 t h k, positive_left34 t h k, positive_right12 t h k, positive_right34 t h k, positive_negativeF t h k⟩
#print axioms strictCertificate
end FourState.Ray
