import Star4.ArcSign
open Set
noncomputable section
namespace Star4
set_option maxHeartbeats 1800000

/-- The four row masses and their complements, in doubled units. -/
structure MassBounds (a b c : ℝ) : Prop where
  x0 : 0 < 1+a+b+c
  x1 : 0 < 1+a-b-c
  x2 : 0 < 1-a+b-c
  x3 : 0 < 1-a-b+c
  upper : a+b+c<1

theorem mass_bounds {B : Table} (h : TableOK B) (hp : Positive B) :
    MassBounds (dCol B).x (dCol B).y (dCol B).z := by
  have hw : mass B 0+mass B 1+mass B 2+mass B 3=2 := by
    have ha := h.cols 0
    have hb := h.cols 1
    rw [Fin.sum_univ_four] at ha hb
    unfold mass
    linarith only [ha,hb]
  have hm (i : I) : 0 < mass B i := add_pos (hp i 0) (hp i 1)
  have ht : mass B 0 < 1 := by
    have hv := h.rows 0
    rw [Fin.sum_univ_four] at hv
    unfold mass
    linarith only [hv,hp 0 2,hp 0 3]
  simp only [dCol,weights]
  constructor <;> linarith only [hw,ht,hm 0,hm 1,hm 2,hm 3]

namespace Sym
variable {m : Sym} {g : V3}

lemma obstruction (h : m.Barrier g) (hp : 0 < m.p*m.q*m.r)
    (ht : 0 < (m.a+m.b+m.c)*m.p*m.q*m.r -
      ((m.p*m.q)^2+(m.q*m.r)^2+(m.r*m.p)^2)) : False := by
  have hn : m.p ≠ 0 := by intro e; simp [e] at hp
  have hn' : m.q ≠ 0 := by intro e; simp [e] at hp
  have hn'' : m.r ≠ 0 := by intro e; simp [e] at hp
  have hq : 0 < m.q*m.r/m.p := by
    apply pos_of_mul_pos_right _ (sq_nonneg m.p)
    have he : m.p^2*(m.q*m.r/m.p)=m.p*m.q*m.r := by field_simp; ring
    rw [he]; exact hp
  let i := Real.sqrt (m.q*m.r/m.p)
  let j := m.r/i
  let k := m.q/i
  have hi : i ≠ 0 := (Real.sqrt_pos.mpr hq).ne'
  have hj : j ≠ 0 := div_ne_zero hn'' hi
  have hk : k ≠ 0 := div_ne_zero hn' hi
  have er : i*j=m.r := by dsimp only [j]; field_simp
  have eq : i*k=m.q := by dsimp only [k]; field_simp
  have ep : j*k=m.p := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hi)
    calc
      _ = (i*k)*(i*j) := by ring
      _ = i^2*m.p := by
        rw [eq,er,show i^2=m.q*m.r/m.p from Real.sq_sqrt hq.le,div_mul_cancel₀ _ hn]
  let T := m.a+m.b+m.c-(i^2+j^2+k^2)
  have hT : 0 < T := by
    apply pos_of_mul_pos_right _ hp.le
    rw [← ep,← eq,← er] at ht ⊢
    dsimp only [T]
    linarith only [ht]
  exact impossible_arc h hi hj hk hT (by dsimp only [T]; ring) ep eq er

theorem positive_product {a b c : ℝ} (hb : m.Barrier g) (bw : MassBounds a b c)
    (ht : m.a+m.b+m.c=1+a^2+b^2+c^2)
    (hp : m.p=b*c-a) (hq : m.q=a*c-b) (hr : m.r=a*b-c) : 0 < a*b*c := by
  by_contra! hn
  rcases hn.eq_or_lt with hz|hneg
  · rcases mul_eq_zero.mp hz with hh|hc
    · rcases mul_eq_zero.mp hh with ha|hb'
      · exact rank_one_impossible hb 1 (-c) (-b)
          (by rw [ht,ha]; ring) (by rw [hp,ha]; ring) (by rw [hq,ha]; ring) (by rw [hr,ha]; ring)
      · exact rank_one_impossible hb (-c) 1 (-a)
          (by rw [ht,hb']; ring) (by rw [hp,hb']; ring) (by rw [hq,hb']; ring) (by rw [hr,hb']; ring)
    · exact rank_one_impossible hb (-b) (-a) 1
        (by rw [ht,hc]; ring) (by rw [hp,hc]; ring) (by rw [hq,hc]; ring) (by rw [hr,hc]; ring)
  have h1 : 0 < m.p*(b*c) := by rw [hp]; linarith only [hneg,sq_nonneg (b*c)]
  have h2 : 0 < m.q*(a*c) := by rw [hq]; linarith only [hneg,sq_nonneg (a*c)]
  have h3 : 0 < m.r*(a*b) := by rw [hr]; linarith only [hneg,sq_nonneg (a*b)]
  have hv : 0 < m.p*m.q*m.r := by
    apply pos_of_mul_pos_right _ (sq_nonneg (a*b*c))
    linarith only [mul_pos (mul_pos h1 h2) h3]
  apply obstruction hb hv
  rw [ht,hp,hq,hr]
  have ht' := mul_pos (mul_pos (mul_pos (mul_pos (neg_pos.mpr hneg) bw.x0) bw.x1) bw.x2) bw.x3
  linarith only [ht']

end Sym
theorem Witness.product {B R : Table} {z : Plane} {a : ℝ} (h : Witness B R z a) :
    0 < (dCol B).x*(dCol B).y*(dCol B).z := by
  have ht := h.marked.toContact
  refine Sym.positive_product h.barrier (mass_bounds (table_ok ht.member) ht.pos) ?_ ?_ ?_ ?_
  all_goals simp only [Minus,pencil,neg3]; ring

#print axioms Witness.product
end Star4
