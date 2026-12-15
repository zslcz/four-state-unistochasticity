import Star4.Planar
import Star4.Born
noncomputable section
namespace Star4
set_option maxHeartbeats 1300000

structure TableOK (B : Table) : Prop where
  nn : ∀ i j, 0 ≤ B i j
  rows : ∀ i, ∑ j, B i j=1
  cols : ∀ j, ∑ i, B i j=1

theorem table_ok {B : Table} (h : B ∈ feasible) : TableOK B := by
  have r := row_norm h
  obtain ⟨U,hu,rfl⟩ := h
  exact ⟨fun i j => Complex.normSq_nonneg _,r,col_norm hu⟩

theorem TableOK.closed {B : Table} (h : TableOK B) (j k : I) : Closed (diff B j k) := by
  have hj := h.cols j
  have hk := h.cols k
  rw [Fin.sum_univ_four] at hj hk
  simp only [Closed,diff]; linarith only [hj,hk]

def walsh (v : V3) : Row :=
  ![(v.x+v.y+v.z)/2,(v.x-v.y-v.z)/2,(-v.x+v.y-v.z)/2,(-v.x-v.y+v.z)/2]
theorem walsh_closed (v : V3) : Closed (walsh v) := by
  norm_num [Closed,walsh]; ring

theorem unlift (v : V3) : lift3 (walsh v)=v := by
  cases v
  norm_num [lift3,walsh]
  refine ⟨?_,?_,?_⟩ <;> ring

theorem lift_inj {a b : Row} (ha : Closed a) (hb : Closed b)
    (h : lift3 a=lift3 b) : a=b := by
  simp only [Closed] at ha hb
  simp only [lift3,V3.mk.injEq] at h
  funext i
  have hi : ∀ l : I, l=0 ∨ l=1 ∨ l=2 ∨ l=3 := by decide
  rcases hi i with rfl|rfl|rfl|rfl <;> linarith only [h.1,h.2.1,h.2.2,ha,hb]

theorem frame_inverse {p q l : V3} {w : Row} {z : Plane}
    (ht : w 0+w 1+w 2+w 3=2) (he : gram p q l=pencil (weights w) z) :
    ∀ i, (walsh p i)^2+(walsh q i)^2+(walsh l i)^2=(w i)^2 := by
  have hw : w 3=2-(w 0+w 1+w 2) := by linarith only [ht]
  simp only [gram,pencil,weights,Sym.mk.injEq,hw] at he
  obtain ⟨a,b,c,d,e,f⟩ := he
  intro i
  have hi : ∀ j : I, j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by decide
  rcases hi i with rfl|rfl|rfl|rfl <;> norm_num [walsh,hw] <;> linarith only [a,b,c,d,e,f]

theorem first_frame {B : Table} {p q : V3} {z : Plane}
    (h : TableOK B) (he : gram p q (fCol B)=Plus B z) (i : I) :
    (walsh p i)^2+(walsh q i)^2=4*B i 0*B i 1 := by
  have hw : mass B 0+mass B 1+mass B 2+mass B 3=2 := by
    have ha := h.cols 0
    have hb := h.cols 1
    rw [Fin.sum_univ_four] at ha hb
    unfold mass
    linarith only [ha,hb]
  have hl : walsh (fCol B)=diff B 0 1 :=
    lift_inj (walsh_closed _) (h.closed 0 1) (unlift _)
  have hh := frame_inverse (p:=p) (q:=q) (w:=mass B) (z:=z) (l:=fCol B) hw he i
  rw [hl] at hh
  simp only [mass,diff] at hh
  linarith only [hh]

#print axioms first_frame
end Star4
