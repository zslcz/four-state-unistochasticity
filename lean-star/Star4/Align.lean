import Star4.Shape
noncomputable section
namespace Star4
set_option maxHeartbeats 1000000
namespace V3
theorem comm (x y : V3) : x.dot y = y.dot x := by unfold dot; ring

def refl (n x : V3) : V3 :=
  let s := 2*(n.dot x)/(n.dot n)
  ⟨x.x-s*n.x,x.y-s*n.y,x.z-s*n.z⟩

lemma refl_dot (n x y : V3) : (n.refl x).dot (n.refl y)=x.dot y := by
  by_cases h : n.dot n = 0
  · simp [refl,h]
  have he (v : V3) : 2*n.dot v/(n.dot n)*(n.dot n) = 2*n.dot v := div_mul_cancel₀ _ h
  let a := 2*n.dot x/(n.dot n)
  let b := 2*n.dot y/(n.dot n)
  have ht : (n.refl x).dot (n.refl y) =
      x.dot y - a*n.dot y - b*n.dot x + a*b*n.dot n := by
    simp only [refl,a,b,dot]; ring
  rw [ht]
  have hx : a*n.dot n=2*n.dot x := he x
  have hy : b*n.dot n=2*n.dot y := he y
  linarith only [congrArg (fun r : ℝ => b*r) hx,congrArg (fun r : ℝ => a*r) hy]

def between (x y : V3) := V3.mk (x.x-y.x) (x.y-y.y) (x.z-y.z)
theorem fixes {x y z : V3} (h : x.dot z=y.dot z) :
    (x.between y).refl z=z := by
  have e : (x.between y).dot z=0 := by
    simp only [between,dot] at h ⊢
    linarith only [h]
  simp [refl,e]

theorem sends {x y : V3} (h : x.dot x=y.dot y) :
    (x.between y).refl x=y := by
  by_cases hn : (x.between y).dot (x.between y)=0
  · have he : x=y := by
      simp only [between,dot] at hn
      have hx := sq_nonneg (x.x-y.x)
      have hy := sq_nonneg (x.y-y.y)
      have hz := sq_nonneg (x.z-y.z)
      have h1 : (x.x-y.x)^2=0 := by linarith only [hx,hy,hz,hn]
      have h2 : (x.y-y.y)^2=0 := by linarith only [hx,hy,hz,hn]
      have h3 : (x.z-y.z)^2=0 := by linarith only [hx,hy,hz,hn]
      have a := sub_eq_zero.mp (sq_eq_zero_iff.mp h1)
      have b := sub_eq_zero.mp (sq_eq_zero_iff.mp h2)
      have c := sub_eq_zero.mp (sq_eq_zero_iff.mp h3)
      cases x; cases y; simp_all only [mk.injEq,and_self]
    rw [he]; exact fixes rfl
  have he : 2*(x.between y).dot x/((x.between y).dot (x.between y))=1 := by
    apply (div_eq_one_iff_eq hn).mpr
    simp only [between,dot] at h ⊢
    linarith only [h]
  simp only [refl,he,one_mul]
  simp [between]

/-- Align two triples with equal Gram matrices by three real reflections.
    No independence, handedness, or determinant assumption. -/
theorem triple {a b c x y z : V3} (ha : a.dot a=x.dot x) (hb : b.dot b=y.dot y)
    (hc : c.dot c=z.dot z) (hbc : b.dot c=y.dot z) (hac : a.dot c=x.dot z)
    (hab : a.dot b=x.dot y) :
    ∃ T : V3 → V3, (∀ p q, (T p).dot (T q)=p.dot q) ∧ T a=x ∧ T b=y ∧ T c=z := by
  let F := (a.between x).refl
  let G := ((F b).between y).refl
  let H := ((G (F c)).between z).refl
  have fp (p q) : (F p).dot (F q)=p.dot q := refl_dot _ _ _
  have gp (p q) : (G p).dot (G q)=p.dot q := refl_dot _ _ _
  have hp (p q) : (H p).dot (H q)=p.dot q := refl_dot _ _ _
  have fa : F a=x := sends ha
  have gb : G (F b)=y := sends ((fp _ _).trans hb)
  have gx : G x=x := fixes (by rw [comm (F b),comm y,← hab,← fp a b,fa])
  have hz : H (G (F c))=z := sends ((gp _ _).trans ((fp _ _).trans hc))
  have hx : H x=x := fixes (by rw [comm (G (F c)),comm z,← hac,← fp a c,← gp (F a) (F c),fa,gx])
  have hy : H y=y := fixes (by rw [comm (G (F c)),comm z,← hbc,← fp b c,← gp (F b) (F c),gb])
  refine ⟨fun p => H (G (F p)),fun p q => (hp _ _).trans ((gp _ _).trans (fp _ _)),?_,?_,hz⟩
  · change H (G (F a))=x
    rw [fa,gx,hx]
  · change H (G (F b))=y
    rw [gb,hy]
end V3

/-- The image of the third coordinate axis prescribes the new column difference. -/
theorem axis {a b c p q g : V3} (h : gram p q g=gram a b c) :
    ∃ e : V3, e.dot e=1 ∧
      e.x*a.x+e.y*b.x+e.z*c.x=g.x ∧
      e.x*a.y+e.y*b.y+e.z*c.y=g.y ∧
      e.x*a.z+e.y*b.z+e.z*c.z=g.z := by
  let i := fun x y z : ℝ => V3.mk x y z
  simp only [gram,Sym.mk.injEq,pow_two] at h
  obtain ⟨T,ht,hx,hy,hz⟩ := V3.triple
    (a:=i p.x q.x g.x) (b:=i p.y q.y g.y) (c:=i p.z q.z g.z)
    (x:=i a.x b.x c.x) (y:=i a.y b.y c.y) (z:=i a.z b.z c.z)
    h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2
  let k := V3.mk 0 0 1
  refine ⟨T k,by rw [ht]; simp [k,V3.dot],?_,?_,?_⟩
  · have e := ht k (i p.x q.x g.x)
    rw [hx] at e
    simpa [k,i,V3.dot] using e
  · have e := ht k (i p.y q.y g.y)
    rw [hy] at e
    simpa [k,i,V3.dot] using e
  · have e := ht k (i p.z q.z g.z)
    rw [hz] at e
    simpa [k,i,V3.dot] using e

#print axioms axis
end Star4
